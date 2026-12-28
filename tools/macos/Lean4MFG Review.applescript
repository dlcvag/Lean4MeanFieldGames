-- Opens Terminal and starts `mfg.py review`, which opens the review window in the browser.
-- Approvals start only from an interactive terminal, so this app doesn't approve anything itself.
-- Build, from the project folder: osacompile -o "Lean4MFG Review.app" tools/macos/"Lean4MFG Review.applescript"
-- The app is built in the project folder, so that folder is the one that holds it.
set repo to POSIX path of ((path to me as text) & "::")
tell application "Terminal"
	activate
	do script "cd " & quoted form of repo & " && python3 tools/mfg.py review; exit"
end tell
