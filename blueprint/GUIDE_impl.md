# Guide for implementation agents

You replace `sorry`s by proofs in the files assigned to you, following the module's blueprint
document `blueprint/Mxx_*.md`, which contains a detailed proof of every declaration.  The
statements are **frozen** (git tag `scaffold-reviewed`): you must not change them.

## Rules

1. **Work only in your worktree** (given in your task; use absolute paths) and only on your
   assigned files.  Commit there with messages ending in
   `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Do not push, do not merge.
   Stage files by name (`git add WeightedL1/…`, `git add blueprint/Mxx_….md`); never
   `git add -A`/`git add .`; never commit `literature`.  Scratch files go in a private
   subdirectory of the scratchpad named after your task.
2. **Statements are frozen.**  Do not change any statement (name, hypotheses, conclusion) of a
   declaration that exists at `scaffold-reviewed`; `python3 scripts/check_statements.py` must
   report no change.  Allowed: new helper lemmas/definitions in your files (`private` if only
   local, otherwise with a docstring); splitting a file (keep it imported by the module file).
   If a frozen statement is false or unprovable as stated, or has a hypothesis the linter flags
   as unused, **stop working on it** and report it with a precise explanation; the coordinator
   decides.  Never weaken a statement to make it provable.
3. **No `sorry` left in what you report as done, no `axiom`, no `admit`, no `native_decide`, no
   `set_option maxHeartbeats` above 800000 (prefer splitting), no `set_option linter.* false`.**
4. **Linter warnings are fixed in the code, never suppressed** (`_h`-prefixed unused hypotheses
   and `have _ := h` count as suppressions).  Your files must build with no warnings other than
   `declaration uses 'sorry'` for declarations not assigned to you.
5. **Follow the blueprint.**  If you deviate (a simpler route, a missing or wrong step), add a
   short note in the module doc, section "Implementation notes", with the declaration name.  A
   mistake in the *paper* goes there too, tagged "NOTEBOOK candidate".
6. **Mathlib first.**  Search Mathlib (`grep -rn` in `.lake/packages/mathlib/Mathlib`, `exact?`,
   `apply?`, `simp?`, `loogle`-style searches by grep) before proving a general fact yourself.
7. **Size.**  Proofs ≤ ~100 lines (split into named helpers), files ≤ 1500 lines, lines ≤ 100
   characters.
8. Build with `lake build WeightedL1.<Module>` (only your files and their dependencies are
   rebuilt).  **Never run `lake update` or `lake exe cache get`.**  At most one `lake` process at
   a time; prefer `lake env lean <file>` for quick checks of a single file.

## Final report

For each assigned declaration: proved / not proved (+ why).  New helper declarations.  Any
statement problem (rule 2).  Implementation notes added.  Last lines of the build output and of
`python3 scripts/check_statements.py`.  The commit hash.
