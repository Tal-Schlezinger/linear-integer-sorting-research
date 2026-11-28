# V52-RECURSION · Corrected prefix-hashing barrier

**Status** Superseded by v56. **Evidence** Corrected analysis and rerun of the earlier implementation.

**Claim corrected** v52 Proposition 2 and the conclusion reused in v54 attributed a growing Θ(n log(w/log n)) cost to prefix-hashing recursion on spread blocks. v56 found that blind Kirkpatrick–Reisch with the minimum trick stays flat on the rerun and withdrew the method-class barrier. A succession of cuts and a single cut have different accounting.

**Read** [v56 §3 correction](../../01_Research_Papers_and_Notes/theory_v56/v56_directions_report.md#3-correction-to-the-projects-notes) · [Rerun code](../../02_Source_Code/theory_v56/jb_check.py) · [Surviving single-cut result](V52-CUT.md)
