/-
  Erdos644/CertR8.lean
  Exact integer-scaled (S = 24000, A = 20160 = 21/25 * S) certificate for Theorem 2:
    f(k, 8) ≤ ⌊21k/25⌋ + 2  for all k ≥ 1.
  Verified purely by Lean 4 kernel reduction (`decide`).
-/
import Erdos644.Checker

namespace Erdos644.CertR8

def S8 : Nat := 24000
def A8 : Nat := 20160

def tmplsR8 : List (Nat × Nat × Nat) := [
  (19, 20, 24),
  (15, 20, 24),
  (13, 22, 24),
  (11, 18, 28),
  (12, 23, 24),
  (10, 19, 28),
  (9, 17, 30)
]

def runs1 : List Run := [(0, 24000)]
def nextRuns1 : List Run := [(0, 8000), (8800, 9600), (10400, 24000)]
def ke1_1 : KillEntryR8 := {
  x0 := 8000, x1 := 8800, gn := 7, gd := 20,
  trees := [
    (.split 1 5872 (.s1 2) (.split 2 4048 (.split 1 8808 (.s1 2) (.split 2 2024 (.split 1 10276 (.s1 2) (.split 2 1012 (.split 1 11010 (.s1 2) (.split 2 506 (.split 0 8400 (.s1 2) (.split 2 253 (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))) (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))))) (.split 0 8400 (.s1 2) (.split 2 759 (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))) (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))))))) (.split 1 11010 (.s1 2) (.split 2 1518 (.split 0 8400 (.s1 2) (.split 2 1265 (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))) (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))))) (.split 0 8400 (.s1 2) (.split 2 1771 (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))) (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))))))))) (.split 1 10276 (.s1 2) (.split 2 3036 (.split 1 11010 (.s1 2) (.split 2 2530 (.split 0 8400 (.s1 2) (.split 2 2277 (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))) (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))))) (.split 0 8400 (.s1 2) (.split 2 2783 (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))) (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))))))) (.split 1 11010 (.s1 2) (.split 2 3542 (.split 0 8400 (.s1 2) (.split 2 3289 (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))) (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))))) (.split 0 8400 (.s1 2) (.split 2 3795 (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))) (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))))))))))) (.split 1 8808 (.s1 2) (.split 2 6072 (.split 1 10276 (.s1 2) (.split 2 5060 (.split 1 11010 (.s1 2) (.split 2 4554 (.split 0 8400 (.s1 2) (.split 2 4301 (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))) (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))))) (.split 0 8400 (.s1 2) (.split 2 4807 (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))) (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))))))) (.split 1 11010 (.s1 2) (.split 2 5566 (.split 0 8400 (.s1 2) (.split 2 5313 (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))) (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))))) (.split 0 8400 (.s1 2) (.split 2 5819 (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))) (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))))))))) (.split 1 10276 (.s1 2) (.split 2 7084 (.split 1 11010 (.s1 2) (.split 2 6578 (.split 0 8400 (.s1 2) (.split 2 6325 (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))) (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))))) (.split 0 8400 (.s1 2) (.split 2 6831 (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))) (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))))))) (.split 1 11010 (.s1 2) (.split 2 7590 (.split 0 8400 (.s1 2) (.split 2 7337 (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))) (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))))) (.split 0 8400 (.s1 2) (.split 1 11247 (.s1 2) (.split 0 8600 (.s1 2) (.s1 2))))))))))))
  ]
}
set_option maxHeartbeats 1000000 in
theorem ke1_1_ok : checkKillEntryR8 tmplsR8 S8 A8 runs1 ke1_1 = true := by decide
def ke1_2 : KillEntryR8 := {
  x0 := 9600, x1 := 10400, gn := 2, gd := 5,
  trees := [
    (.split 1 5088 (.s1 2) (.split 2 4032 (.split 1 7632 (.s1 1) (.split 2 2016 (.split 1 8904 (.s1 2) (.split 2 1008 (.split 1 9540 (.s1 2) (.split 2 504 (.split 0 10000 (.split 1 9858 (.s1 2) (.split 2 252 (.split 0 9800 (.s1 2) (.s1 2)) (.split 0 9800 (.s1 2) (.s1 2)))) (.split 2 252 (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 126 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))) (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 378 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))))) (.split 0 10000 (.split 1 9858 (.s1 2) (.split 2 756 (.split 0 9800 (.s1 2) (.s1 2)) (.split 0 9800 (.s1 2) (.s1 2)))) (.split 2 756 (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 630 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))) (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 882 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))))))) (.split 1 9540 (.s1 2) (.split 2 1512 (.split 0 10000 (.split 1 9858 (.s1 2) (.split 2 1260 (.split 0 9800 (.s1 2) (.s1 2)) (.split 0 9800 (.s1 2) (.s1 2)))) (.split 2 1260 (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 1134 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))) (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 1386 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))))) (.split 0 10000 (.split 1 9858 (.s1 2) (.split 2 1764 (.split 0 9800 (.s1 2) (.s1 2)) (.split 0 9800 (.s1 2) (.s1 2)))) (.split 2 1764 (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 1638 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))) (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 1890 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))))))))) (.split 1 8904 (.s1 2) (.split 2 3024 (.split 1 9540 (.s1 2) (.split 2 2520 (.split 0 10000 (.split 1 9858 (.s1 2) (.split 2 2268 (.split 0 9800 (.s1 2) (.s1 2)) (.split 0 9800 (.s1 2) (.s1 2)))) (.split 2 2268 (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 2142 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))) (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 2394 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))))) (.split 0 10000 (.split 1 9858 (.s1 2) (.split 2 2772 (.split 0 9800 (.s1 2) (.s1 2)) (.split 0 9800 (.s1 2) (.s1 2)))) (.split 2 2772 (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 2646 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))) (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 2898 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))))))) (.split 1 9540 (.s1 2) (.split 2 3528 (.split 0 10000 (.split 1 9858 (.s1 2) (.split 2 3276 (.split 0 9800 (.s1 2) (.s1 2)) (.split 0 9800 (.s1 2) (.s1 2)))) (.split 2 3276 (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 3150 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))) (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 3402 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))))) (.split 0 10000 (.split 1 9858 (.s1 2) (.split 2 3780 (.split 0 9800 (.s1 2) (.s1 2)) (.split 0 9800 (.s1 2) (.s1 2)))) (.split 2 3780 (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 3654 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))) (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 3906 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))))))))))) (.split 1 7632 (.s1 2) (.split 2 6048 (.split 1 8904 (.s1 2) (.split 2 5040 (.split 1 9540 (.s1 2) (.split 2 4536 (.split 0 10000 (.split 1 9858 (.s1 2) (.split 2 4284 (.split 0 9800 (.s1 2) (.s1 2)) (.split 0 9800 (.s1 2) (.s1 2)))) (.split 2 4284 (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 4158 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))) (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 4410 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))))) (.split 0 10000 (.split 1 9858 (.s1 2) (.split 2 4788 (.split 0 9800 (.s1 2) (.s1 2)) (.split 0 9800 (.s1 2) (.s1 2)))) (.split 2 4788 (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 4662 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))) (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 4914 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))))))) (.split 1 9540 (.s1 2) (.split 2 5544 (.split 0 10000 (.split 1 9858 (.s1 2) (.split 2 5292 (.split 0 9800 (.s1 2) (.s1 2)) (.split 0 9800 (.s1 2) (.s1 2)))) (.split 2 5292 (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 5166 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))) (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 5418 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))))) (.split 0 10000 (.split 1 9858 (.s1 2) (.split 2 5796 (.split 0 9800 (.s1 2) (.s1 2)) (.split 0 9800 (.s1 2) (.s1 2)))) (.split 2 5796 (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 5670 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))) (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 5922 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))))))))) (.split 1 8904 (.s1 2) (.split 2 7056 (.split 1 9540 (.s1 2) (.split 2 6552 (.split 0 10000 (.split 1 9858 (.s1 2) (.split 2 6300 (.split 0 9800 (.s1 2) (.s1 2)) (.split 0 9800 (.s1 2) (.s1 2)))) (.split 2 6300 (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 6174 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))) (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 6426 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))))) (.split 0 10000 (.split 1 9858 (.s1 2) (.split 2 6804 (.split 0 9800 (.s1 2) (.s1 2)) (.split 0 9800 (.s1 2) (.s1 2)))) (.split 2 6804 (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 6678 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))) (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 6930 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))))))) (.split 1 9540 (.s1 2) (.split 2 7560 (.split 0 10000 (.split 1 9858 (.s1 2) (.split 2 7308 (.split 0 9800 (.s1 2) (.s1 2)) (.split 0 9800 (.s1 2) (.s1 2)))) (.split 2 7308 (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 7182 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))) (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 7434 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))))) (.split 0 10000 (.split 1 9858 (.s1 2) (.split 2 7812 (.split 0 9800 (.s1 2) (.s1 2)) (.split 0 9800 (.s1 2) (.s1 2)))) (.split 0 10200 (.s1 2) (.split 1 9678 (.s1 2) (.split 2 7692 (.split 0 10300 (.s1 2) (.s1 2)) (.split 0 10300 (.s1 2) (.s1 2))))))))))))))
  ]
}
set_option maxHeartbeats 1000000 in
theorem ke1_2_ok : checkKillEntryR8 tmplsR8 S8 A8 runs1 ke1_2 = true := by decide
def iter1 : IterStepR8 := { runs := runs1, nextRuns := nextRuns1, kills := [ke1_1, ke1_2] }
theorem iter1_split_ok : checkRunsSplit runs1 nextRuns1 (iter1.kills.map fun ke => (ke.x0, ke.x1)) = true := by decide
theorem iter1_ok : checkIterStepR8 tmplsR8 S8 A8 iter1 = true := by
  unfold checkIterStepR8; dsimp only []
  rw [show checkRunsSplit iter1.runs iter1.nextRuns (iter1.kills.map fun ke => (ke.x0, ke.x1)) = true from iter1_split_ok]
  simp only [iter1, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, ke1_1_ok, ke1_2_ok]

def runs2 : List Run := [(0, 8000), (8800, 9600), (10400, 24000)]
def nextRuns2 : List Run := [(0, 7200), (12000, 24000)]
def ke2_1 : KillEntryR8 := {
  x0 := 7200, x1 := 8000, gn := 1, gd := 2,
  trees := [
    (.s1 2),
    (.s1 3),
    .prune,
    (.s1 2),
    (.s1 5),
    .prune,
    .prune,
    .prune,
    .prune
  ]
}
set_option maxHeartbeats 1000000 in
theorem ke2_1_ok : checkKillEntryR8 tmplsR8 S8 A8 runs2 ke2_1 = true := by decide
def ke2_2 : KillEntryR8 := {
  x0 := 8800, x1 := 9600, gn := 2, gd := 5,
  trees := [
    (.s1 2),
    .prune,
    .prune,
    (.s1 2),
    .prune,
    .prune,
    (.split 2 4000 (.split 2 2000 (.split 2 1000 (.split 2 500 (.split 0 9200 (.s1 2) (.s1 2)) (.split 0 9200 (.s1 2) (.s1 2))) (.split 2 1500 (.split 0 9200 (.s1 2) (.s1 2)) (.split 0 9200 (.s1 2) (.s1 2)))) (.split 2 3000 (.split 2 2500 (.split 0 9200 (.s1 2) (.s1 2)) (.split 0 9200 (.s1 2) (.s1 2))) (.split 2 3500 (.split 0 9200 (.s1 2) (.s1 2)) (.split 0 9200 (.s1 2) (.s1 2))))) (.split 2 6000 (.split 2 5000 (.split 2 4500 (.split 0 9200 (.s1 2) (.s1 2)) (.split 0 9200 (.s1 2) (.s1 2))) (.split 2 5500 (.split 0 9200 (.s1 2) (.s1 2)) (.split 0 9200 (.s1 2) (.s1 2)))) (.split 2 7000 (.split 2 6500 (.split 0 9200 (.s1 2) (.s1 2)) (.split 0 9200 (.s1 2) (.s1 2))) (.split 2 7500 (.split 0 9200 (.s1 2) (.s1 2)) (.split 0 9200 (.s1 2) (.s1 2)))))),
    .prune,
    .prune
  ]
}
set_option maxHeartbeats 1000000 in
theorem ke2_2_ok : checkKillEntryR8 tmplsR8 S8 A8 runs2 ke2_2 = true := by decide
def ke2_3 : KillEntryR8 := {
  x0 := 10400, x1 := 12000, gn := 1, gd := 2,
  trees := [
    (.s1 2),
    .prune,
    .prune,
    .prune,
    .prune,
    .prune,
    .prune,
    .prune,
    .prune
  ]
}
set_option maxHeartbeats 1000000 in
theorem ke2_3_ok : checkKillEntryR8 tmplsR8 S8 A8 runs2 ke2_3 = true := by decide
def iter2 : IterStepR8 := { runs := runs2, nextRuns := nextRuns2, kills := [ke2_1, ke2_2, ke2_3] }
theorem iter2_split_ok : checkRunsSplit runs2 nextRuns2 (iter2.kills.map fun ke => (ke.x0, ke.x1)) = true := by decide
theorem iter2_ok : checkIterStepR8 tmplsR8 S8 A8 iter2 = true := by
  unfold checkIterStepR8; dsimp only []
  rw [show checkRunsSplit iter2.runs iter2.nextRuns (iter2.kills.map fun ke => (ke.x0, ke.x1)) = true from iter2_split_ok]
  simp only [iter2, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, ke2_1_ok, ke2_2_ok, ke2_3_ok]

def runs3 : List Run := [(0, 7200), (12000, 24000)]
def nextRuns3 : List Run := [(0, 4000), (12800, 24000)]
def ke3_1 : KillEntryR8 := {
  x0 := 4000, x1 := 7200, gn := 1, gd := 2,
  trees := [
    (.s1 2),
    .prune,
    .prune,
    .prune
  ]
}
set_option maxHeartbeats 1000000 in
theorem ke3_1_ok : checkKillEntryR8 tmplsR8 S8 A8 runs3 ke3_1 = true := by decide
def ke3_2 : KillEntryR8 := {
  x0 := 12000, x1 := 12800, gn := 3, gd := 20,
  trees := [
    (.s1 1),
    .prune,
    .prune,
    .prune
  ]
}
set_option maxHeartbeats 1000000 in
theorem ke3_2_ok : checkKillEntryR8 tmplsR8 S8 A8 runs3 ke3_2 = true := by decide
def iter3 : IterStepR8 := { runs := runs3, nextRuns := nextRuns3, kills := [ke3_1, ke3_2] }
theorem iter3_split_ok : checkRunsSplit runs3 nextRuns3 (iter3.kills.map fun ke => (ke.x0, ke.x1)) = true := by decide
theorem iter3_ok : checkIterStepR8 tmplsR8 S8 A8 iter3 = true := by
  unfold checkIterStepR8; dsimp only []
  rw [show checkRunsSplit iter3.runs iter3.nextRuns (iter3.kills.map fun ke => (ke.x0, ke.x1)) = true from iter3_split_ok]
  simp only [iter3, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, ke3_1_ok, ke3_2_ok]

def runs4 : List Run := [(0, 4000), (12800, 24000)]
def nextRuns4 : List Run := [(13600, 24000)]
def ke4_1 : KillEntryR8 := {
  x0 := 0, x1 := 4000, gn := 1, gd := 2,
  trees := [
    (.s1 0),
    (.s1 6),
    (.s1 4),
    .prune
  ]
}
set_option maxHeartbeats 1000000 in
theorem ke4_1_ok : checkKillEntryR8 tmplsR8 S8 A8 runs4 ke4_1 = true := by decide
def ke4_2 : KillEntryR8 := {
  x0 := 12800, x1 := 13600, gn := 1, gd := 2,
  trees := [
    (.s1 1),
    .prune,
    .prune,
    .prune
  ]
}
set_option maxHeartbeats 1000000 in
theorem ke4_2_ok : checkKillEntryR8 tmplsR8 S8 A8 runs4 ke4_2 = true := by decide
def iter4 : IterStepR8 := { runs := runs4, nextRuns := nextRuns4, kills := [ke4_1, ke4_2] }
theorem iter4_split_ok : checkRunsSplit runs4 nextRuns4 (iter4.kills.map fun ke => (ke.x0, ke.x1)) = true := by decide
theorem iter4_ok : checkIterStepR8 tmplsR8 S8 A8 iter4 = true := by
  unfold checkIterStepR8; dsimp only []
  rw [show checkRunsSplit iter4.runs iter4.nextRuns (iter4.kills.map fun ke => (ke.x0, ke.x1)) = true from iter4_split_ok]
  simp only [iter4, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, ke4_1_ok, ke4_2_ok]

end Erdos644.CertR8
