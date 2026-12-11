/- Erdos644/CertR7Iter7.lean — Iteration 7 of Theorem 1 (173k/200) -/
import Erdos644.CertR7Base

namespace Erdos644.CertR7

def runs7 : List Run := [(0, 563200), (2150400, 4096000)]
def nextRuns7 : List Run := [(0, 358400), (2150400, 4096000)]

def tr7_1_1 : BoxTreeR7 := (.s1 0)
theorem tr7_1_1_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs7 tr7_1_1 358400 563200 0 563200 0 563200 = true := by decide
def tr7_1_2 : BoxTreeR7 := .prune
theorem tr7_1_2_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs7 tr7_1_2 358400 563200 0 563200 2150400 4096000 = true := by decide
def tr7_1_3 : BoxTreeR7 := .prune
theorem tr7_1_3_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs7 tr7_1_3 358400 563200 2150400 4096000 0 563200 = true := by decide
def tr7_1_4 : BoxTreeR7 := .prune
theorem tr7_1_4_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs7 tr7_1_4 358400 563200 2150400 4096000 2150400 4096000 = true := by decide
def ke7_1 : KillEntryR7 := { x0 := 358400, x1 := 563200, gn := 1, gd := 2, trees := [tr7_1_1, tr7_1_2, tr7_1_3, tr7_1_4] }
theorem ke7_1_ok : checkKillEntryR7 s1TmplsR7 smTmplsR7 S7 A7 runs7 ke7_1 = true := by
  unfold checkKillEntryR7
  dsimp only [ke7_1]
  have hpre : (decide (563200 ≤ A7) && decide (2 > 0) && decide (1 ≤ 2)) = true := by decide
  have hlen : decide (([tr7_1_1, tr7_1_2, tr7_1_3, tr7_1_4]).length = (runs7.flatMap fun rb => runs7.map fun rc => (rb, rc)).length) = true := by decide
  have hall : ((runs7.flatMap fun rb => runs7.map fun rc => (rb, rc)).zip [tr7_1_1, tr7_1_2, tr7_1_3, tr7_1_4]).all (fun pr => checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs7 pr.2 358400 563200 pr.1.1.1 pr.1.1.2 pr.1.2.1 pr.1.2.2) = true := by
    change ([((0, 563200), (0, 563200)), ((0, 563200), (2150400, 4096000)), ((2150400, 4096000), (0, 563200)), ((2150400, 4096000), (2150400, 4096000))].zip [tr7_1_1, tr7_1_2, tr7_1_3, tr7_1_4]).all _ = true
    simp only [List.zip, List.zipWith, List.all_cons, List.all_nil, Bool.and_true, tr7_1_1_ok, tr7_1_2_ok, tr7_1_3_ok, tr7_1_4_ok]
  rw [hpre, hlen, hall]; rfl

def iter7 : IterStepR7 := { runs := runs7, nextRuns := nextRuns7, kills := [ke7_1] }
theorem iter7_split_ok : checkRunsSplit runs7 nextRuns7 (iter7.kills.map fun ke => (ke.x0, ke.x1)) = true := by decide
theorem iter7_ok : checkIterStepR7 s1TmplsR7 smTmplsR7 S7 A7 iter7 = true := by
  unfold checkIterStepR7; dsimp only []
  rw [show checkRunsSplit iter7.runs iter7.nextRuns (iter7.kills.map fun ke => (ke.x0, ke.x1)) = true from iter7_split_ok]
  simp only [iter7, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, ke7_1_ok]

end Erdos644.CertR7
