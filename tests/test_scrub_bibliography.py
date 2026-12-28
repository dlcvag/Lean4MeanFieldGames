"""Tests for tools/release/scrub_bibliography.py, on a small fixture."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools" / "release"))
import scrub_bibliography as sb  # noqa: E402

FIXTURE = r'''% a comment with abstract = {not a field}
@string{jan = "January"}

@article{Key1,
  author = {Smith, J. and {M{\"u}ller}, K.},
  title = {A {Nested {Brace}} title},
  abstract = {Line one with {nested {braces}} and a {brace} pair.
    Line two, still the abstract, with a comma, and = signs.},
  year = {2020},
  date-added = {2019-04-01 14:06:51 +0300},
  note = "quoted {x} {\"q} # text" # jan,
  local-url = {/Files/a\_b.pdf},
  doi = {10.1/x}
}

@book{Key2,
  title = {Book},
  timestamp = {Thu, 13 Aug 2020 12:44:43 +0200},
  furthernotes = {Notes {with
  braces}},
  year = 1999,
  Abstract = "quoted abstract {with} braces",
  publisher = {P},
  added-at = {2015-07-21T13:20:40.000+0200}
}
'''

KEEP = r'''% a comment with abstract = {not a field}
@string{jan = "January"}

@article{Key1,
  author = {Smith, J. and {M{\"u}ller}, K.},
  title = {A {Nested {Brace}} title},
  year = {2020},
  note = "quoted {x} {\"q} # text" # jan,
  doi = {10.1/x}
}

@book{Key2,
  title = {Book},
  year = 1999,
  publisher = {P},
}
'''


class ScrubTests(unittest.TestCase):
    def test_scrub_fixture(self):
        new, removed = sb.scrub(FIXTURE)
        self.assertEqual(new, KEEP)
        self.assertEqual(removed["abstract"], 2)
        self.assertEqual(removed["date-added"], 1)
        self.assertEqual(removed["local-url"], 1)
        self.assertEqual(removed["furthernotes"], 1)
        self.assertEqual(removed["timestamp"], 1)
        self.assertEqual(removed["added-at"], 1)

    def test_idempotent(self):
        once, _ = sb.scrub(FIXTURE)
        twice, removed = sb.scrub(once)
        self.assertEqual(once, twice)
        self.assertEqual(sum(removed.values()), 0)

    def test_nothing_to_remove_is_identity(self):
        text = "@article{A,\n  title = {T},\n  year = {1}\n}\n"
        new, removed = sb.scrub(text)
        self.assertEqual(new, text)
        self.assertFalse(removed)

    def test_custom_fields(self):
        new, removed = sb.scrub("@misc{A,\n  priority = {2},\n  title = {T}\n}\n", ("priority",))
        self.assertEqual(new, "@misc{A,\n  title = {T}\n}\n")
        self.assertEqual(removed["priority"], 1)

    def test_priority_removed_by_default(self):
        # Owner's decision of 9 December 2026: priority fields are internal triage.
        new, removed = sb.scrub("@misc{A,\n  priority = {2},\n  title = {T}\n}\n")
        self.assertEqual(new, "@misc{A,\n  title = {T}\n}\n")
        self.assertEqual(removed["priority"], 1)

    def test_unbalanced_raises(self):
        with self.assertRaises(sb.BibError):
            sb.scrub("@misc{A,\n  abstract = {oops\n}\n")


if __name__ == "__main__":
    unittest.main()
