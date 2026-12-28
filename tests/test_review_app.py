"""The review window's server: it answers only its own page, and approves only what was shown."""

import http.client
import io
import json
import sys
import threading
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import review_app  # noqa: E402


class RecordedComparisonTests(unittest.TestCase):
    def test_the_comparison_is_the_one_a_record_names_newest_first(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "reviews").mkdir()
            for name, text in (("A.comparison.md", "old"), ("A.codex.comparison.md", "codex"),
                               ("A.antigravity.comparison.md", "other"),
                               ("A.second-opinion.comparison.md", "second")):
                (root / "reviews" / name).write_text(text, encoding="utf-8")
            record = lambda system, name, kind="agent": {
                "kind": kind, "system": system, "comparison": f"reviews/{name}"}
            self.assertIsNone(review_app.recorded_comparison(root, []))
            reviews = [record("antigravity", "A.antigravity.comparison.md")]
            self.assertEqual(review_app.recorded_comparison(root, reviews).read_text(), "other")
            # Newest first, and a second opinion's file or a missing one is skipped.
            reviews += [record("codex", "A.codex.comparison.md"),
                        record("codex", "A.second-opinion.comparison.md"),
                        record("codex", "A.gone.comparison.md")]
            self.assertEqual(review_app.recorded_comparison(root, reviews).read_text(), "codex")
            # An unsuffixed file counts only when a record names it.
            self.assertEqual(review_app.recorded_comparison(
                root, [record("claude", "A.comparison.md", "objection")]).read_text(), "old")
            self.assertIsNone(review_app.recorded_comparison(root, [{"kind": "human"}]))


class ReviewServerTests(unittest.TestCase):
    def setUp(self):
        self.approved = []
        self.ready, self.waiting, self.earlier = ["A"], ["B"], ["E"]
        self.data = {"A": {"fingerprint": "f-a", "second_allowed": True},
                     "B": {"fingerprint": "f-b"}, "E": {"fingerprint": "f-e"}}
        self.sent = []
        started = threading.Event()
        self.address = {}
        real = review_app.ThreadingHTTPServer

        class Recording(real):
            def __init__(server, *args, **kwargs):
                super().__init__(*args, **kwargs)
                self.address["port"] = server.server_address[1]
                started.set()

        def approve(note_id, fingerprint, comment):
            if fingerprint != self.data[note_id]["fingerprint"]:
                return "changed"
            self.approved.append((note_id, comment))
            return ""

        def reaudit(note_id, fingerprint, comment):
            if fingerprint != self.data[note_id]["fingerprint"]:
                return "changed"
            self.sent.append((note_id, comment))
            return ""

        self.result = {}
        patch = mock.patch.object(review_app, "ThreadingHTTPServer", Recording)
        patch.start()
        self.addCleanup(patch.stop)
        self.out = io.StringIO()

        def run():
            with redirect_stdout(self.out):
                self.result["count"] = review_app.serve(
                    Path("."), self.ready, self.waiting, self.data, approve, open_browser=False,
                    earlier=self.earlier, reaudit=reaudit)

        self.thread = threading.Thread(target=run, daemon=True)
        self.thread.start()
        started.wait(5)
        self.port = self.address["port"]
        for _ in range(100):
            if "?t=" in self.out.getvalue():
                break
            threading.Event().wait(0.02)
        self.token = self.out.getvalue().split("?t=")[1].split()[0]

    def tearDown(self):
        if self.thread.is_alive():
            self.request("POST", "/finish", {})
            self.thread.join(5)

    def request(self, method, path, body=None, token=None, host=None):
        connection = http.client.HTTPConnection("127.0.0.1", self.port, timeout=5)
        headers = {"Host": host or f"127.0.0.1:{self.port}", "Content-Type": "application/json"}
        if token is not False:
            headers["X-Review-Token"] = token or self.token
        connection.request(method, path, json.dumps(body) if body is not None else None, headers)
        response = connection.getresponse()
        return response.status, response.read().decode("utf-8")

    def test_without_the_token_nothing_is_served_or_approved(self):
        self.assertEqual(self.request("GET", "/data", token=False)[0], 403)
        self.assertEqual(self.request("POST", "/approve", {"id": "A", "fingerprint": "f-a"},
                                      token="wrong")[0], 403)
        self.assertEqual(self.approved, [])

    def test_another_host_name_is_refused(self):
        status, _ = self.request("GET", "/data", host=f"evil.example:{self.port}")
        self.assertEqual(status, 403)

    def test_the_page_and_data_are_served(self):
        status, body = self.request("GET", f"/?t={self.token}", token=False)
        self.assertEqual(status, 200)
        self.assertIn("Awaiting your review", body)
        status, body = self.request("GET", "/data")
        self.assertEqual(json.loads(body)["ready"], ["A"])

    def test_only_a_ready_item_with_its_shown_fingerprint_is_approved(self):
        self.assertEqual(self.request("POST", "/approve", {"id": "B", "fingerprint": "f-b"})[0], 400)
        self.assertEqual(self.request("POST", "/approve", {"id": "A", "fingerprint": "old"})[0], 409)
        self.assertEqual(self.request("POST", "/approve", {"id": "A", "fingerprint": "f-a"})[0], 200)
        self.assertEqual(self.request("POST", "/approve", {"id": "A", "fingerprint": "f-a"})[0], 400)
        self.assertEqual(self.approved, [("A", "")])

    def test_an_approval_keeps_its_comment(self):
        self.request("POST", "/approve", {"id": "A", "fingerprint": "f-a", "comment": " fine "})
        self.assertEqual(self.approved, [("A", "fine")])

    def test_sending_back_needs_a_comment_and_the_shown_fingerprint(self):
        self.assertEqual(self.request("POST", "/reaudit", {"id": "E", "fingerprint": "f-e"})[0], 400)
        self.assertEqual(self.request("POST", "/reaudit", {"id": "E", "fingerprint": "old",
                                                            "comment": "x"})[0], 409)
        self.assertEqual(self.request("POST", "/reaudit", {"id": "Z", "fingerprint": "f-z",
                                                            "comment": "x"})[0], 400)
        for note in ("A", "B", "E"):
            body = {"id": note, "fingerprint": f"f-{note.lower()}", "comment": "check p"}
            self.assertEqual(self.request("POST", "/reaudit", body)[0], 200)
        self.assertEqual([n for n, _ in self.sent], ["A", "B", "E"])
        # Once sent back, it can't be approved in the same session.
        self.assertEqual(self.request("POST", "/approve", {"id": "A", "fingerprint": "f-a"})[0], 400)

    def test_finish_stops_and_counts(self):
        self.request("POST", "/approve", {"id": "A", "fingerprint": "f-a"})
        self.assertEqual(self.request("POST", "/finish", {})[0], 200)
        self.thread.join(5)
        self.assertFalse(self.thread.is_alive())
        self.assertEqual(self.result["count"], {"approved": 1, "sent_back": 0, "second": []})

    def test_a_second_opinion_is_asked_once_and_only_where_allowed(self):
        self.assertEqual(self.request("POST", "/second", {"id": "B"})[0], 400)
        self.assertEqual(self.request("POST", "/second", {"id": "A"})[0], 200)
        self.assertEqual(self.request("POST", "/second", {"id": "A"})[0], 400)
        self.request("POST", "/finish", {})
        self.thread.join(5)
        self.assertEqual(self.result["count"]["second"], ["A"])


if __name__ == "__main__":
    unittest.main()
