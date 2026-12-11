/- Erdos644/CertR7Iter2.lean — Iteration 2 of Theorem 1 (173k/200) -/
import Erdos644.CertR7Base

namespace Erdos644.CertR7

def runs2 : List Run := [(0, 1126400), (1536000, 1689600), (1843200, 4096000)]
def nextRuns2 : List Run := [(0, 972800), (1536000, 1587200), (1843200, 4096000)]

def tr2_1_1 : BoxTreeR7 := (.s1 0)
theorem tr2_1_1_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_1_1 972800 1126400 0 1126400 0 1126400 = true := by decide
def tr2_1_2 : BoxTreeR7 := (.s1 2)
theorem tr2_1_2_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_1_2 972800 1126400 0 1126400 1536000 1689600 = true := by decide
def tr2_1_3 : BoxTreeR7 := .prune
theorem tr2_1_3_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_1_3 972800 1126400 0 1126400 1843200 4096000 = true := by decide
def tr2_1_4 : BoxTreeR7 := (.s1 1)
theorem tr2_1_4_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_1_4 972800 1126400 1536000 1689600 0 1126400 = true := by decide
def tr2_1_5 : BoxTreeR7 := (.sm 0 [[[634880,337920],[762880,773120],[1454080,81920],[1024000,0,0],[0,1587200,0],[691200,0,896000]], [[788480,184320],[839680,696320],[1300480,389120],[870400,0,0],[0,1433600,0],[614400,0,972800]], [[788480,184320],[686080,1003520],[1454080,81920],[870400,0,0],[0,1587200,0],[614400,0,819200]], [[942080,30720],[762880,926720],[1300480,389120],[716800,0,0],[0,1433600,0],[537600,0,896000]], [[634880,491520],[839680,696320],[1454080,81920],[1024000,0,0],[0,1433600,0],[614400,0,819200]], [[788480,337920],[916480,619520],[1300480,389120],[870400,0,0],[0,1280000,0],[537600,0,896000]], [[788480,337920],[762880,926720],[1454080,81920],[870400,0,0],[0,1433600,0],[537600,0,742400]], [[942080,184320],[839680,849920],[1300480,389120],[716800,0,0],[0,1280000,0],[460800,0,819200]]])
theorem tr2_1_5_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_1_5 972800 1126400 1536000 1689600 1536000 1689600 = true := by decide
def tr2_1_6 : BoxTreeR7 := .prune
theorem tr2_1_6_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_1_6 972800 1126400 1536000 1689600 1843200 4096000 = true := by decide
def tr2_1_7 : BoxTreeR7 := .prune
theorem tr2_1_7_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_1_7 972800 1126400 1843200 4096000 0 1126400 = true := by decide
def tr2_1_8 : BoxTreeR7 := .prune
theorem tr2_1_8_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_1_8 972800 1126400 1843200 4096000 1536000 1689600 = true := by decide
def tr2_1_9 : BoxTreeR7 := .prune
theorem tr2_1_9_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_1_9 972800 1126400 1843200 4096000 1843200 4096000 = true := by decide
def ke2_1 : KillEntryR7 := { x0 := 972800, x1 := 1126400, gn := 1, gd := 2, trees := [tr2_1_1, tr2_1_2, tr2_1_3, tr2_1_4, tr2_1_5, tr2_1_6, tr2_1_7, tr2_1_8, tr2_1_9] }
theorem ke2_1_ok : checkKillEntryR7 s1TmplsR7 smTmplsR7 S7 A7 runs2 ke2_1 = true := by
  unfold checkKillEntryR7
  dsimp only [ke2_1]
  have hpre : (decide (1126400 ≤ A7) && decide (2 > 0) && decide (1 ≤ 2)) = true := by decide
  have hlen : decide (([tr2_1_1, tr2_1_2, tr2_1_3, tr2_1_4, tr2_1_5, tr2_1_6, tr2_1_7, tr2_1_8, tr2_1_9]).length = (runs2.flatMap fun rb => runs2.map fun rc => (rb, rc)).length) = true := by decide
  have hall : ((runs2.flatMap fun rb => runs2.map fun rc => (rb, rc)).zip [tr2_1_1, tr2_1_2, tr2_1_3, tr2_1_4, tr2_1_5, tr2_1_6, tr2_1_7, tr2_1_8, tr2_1_9]).all (fun pr => checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 pr.2 972800 1126400 pr.1.1.1 pr.1.1.2 pr.1.2.1 pr.1.2.2) = true := by
    change ([((0, 1126400), (0, 1126400)), ((0, 1126400), (1536000, 1689600)), ((0, 1126400), (1843200, 4096000)), ((1536000, 1689600), (0, 1126400)), ((1536000, 1689600), (1536000, 1689600)), ((1536000, 1689600), (1843200, 4096000)), ((1843200, 4096000), (0, 1126400)), ((1843200, 4096000), (1536000, 1689600)), ((1843200, 4096000), (1843200, 4096000))].zip [tr2_1_1, tr2_1_2, tr2_1_3, tr2_1_4, tr2_1_5, tr2_1_6, tr2_1_7, tr2_1_8, tr2_1_9]).all _ = true
    simp only [List.zip, List.zipWith, List.all_cons, List.all_nil, Bool.and_true, tr2_1_1_ok, tr2_1_2_ok, tr2_1_3_ok, tr2_1_4_ok, tr2_1_5_ok, tr2_1_6_ok, tr2_1_7_ok, tr2_1_8_ok, tr2_1_9_ok]
  rw [hpre, hlen, hall]; rfl

def tr2_2_1 : BoxTreeR7 := (.s1 0)
theorem tr2_2_1_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_2_1 1587200 1689600 0 1126400 0 1126400 = true := by decide
def tr2_2_2 : BoxTreeR7 := .prune
theorem tr2_2_2_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_2_2 1587200 1689600 0 1126400 1536000 1689600 = true := by decide
def tr2_2_3 : BoxTreeR7 := .prune
theorem tr2_2_3_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_2_3 1587200 1689600 0 1126400 1843200 4096000 = true := by decide
def tr2_2_4 : BoxTreeR7 := .prune
theorem tr2_2_4_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_2_4 1587200 1689600 1536000 1689600 0 1126400 = true := by decide
def tr2_2_5 : BoxTreeR7 := .prune
theorem tr2_2_5_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_2_5 1587200 1689600 1536000 1689600 1536000 1689600 = true := by decide
def tr2_2_6 : BoxTreeR7 := .prune
theorem tr2_2_6_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_2_6 1587200 1689600 1536000 1689600 1843200 4096000 = true := by decide
def tr2_2_7 : BoxTreeR7 := .prune
theorem tr2_2_7_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_2_7 1587200 1689600 1843200 4096000 0 1126400 = true := by decide
def tr2_2_8 : BoxTreeR7 := .prune
theorem tr2_2_8_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_2_8 1587200 1689600 1843200 4096000 1536000 1689600 = true := by decide
def tr2_2_9 : BoxTreeR7 := .prune
theorem tr2_2_9_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 tr2_2_9 1587200 1689600 1843200 4096000 1843200 4096000 = true := by decide
def ke2_2 : KillEntryR7 := { x0 := 1587200, x1 := 1689600, gn := 1, gd := 2, trees := [tr2_2_1, tr2_2_2, tr2_2_3, tr2_2_4, tr2_2_5, tr2_2_6, tr2_2_7, tr2_2_8, tr2_2_9] }
theorem ke2_2_ok : checkKillEntryR7 s1TmplsR7 smTmplsR7 S7 A7 runs2 ke2_2 = true := by
  unfold checkKillEntryR7
  dsimp only [ke2_2]
  have hpre : (decide (1689600 ≤ A7) && decide (2 > 0) && decide (1 ≤ 2)) = true := by decide
  have hlen : decide (([tr2_2_1, tr2_2_2, tr2_2_3, tr2_2_4, tr2_2_5, tr2_2_6, tr2_2_7, tr2_2_8, tr2_2_9]).length = (runs2.flatMap fun rb => runs2.map fun rc => (rb, rc)).length) = true := by decide
  have hall : ((runs2.flatMap fun rb => runs2.map fun rc => (rb, rc)).zip [tr2_2_1, tr2_2_2, tr2_2_3, tr2_2_4, tr2_2_5, tr2_2_6, tr2_2_7, tr2_2_8, tr2_2_9]).all (fun pr => checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs2 pr.2 1587200 1689600 pr.1.1.1 pr.1.1.2 pr.1.2.1 pr.1.2.2) = true := by
    change ([((0, 1126400), (0, 1126400)), ((0, 1126400), (1536000, 1689600)), ((0, 1126400), (1843200, 4096000)), ((1536000, 1689600), (0, 1126400)), ((1536000, 1689600), (1536000, 1689600)), ((1536000, 1689600), (1843200, 4096000)), ((1843200, 4096000), (0, 1126400)), ((1843200, 4096000), (1536000, 1689600)), ((1843200, 4096000), (1843200, 4096000))].zip [tr2_2_1, tr2_2_2, tr2_2_3, tr2_2_4, tr2_2_5, tr2_2_6, tr2_2_7, tr2_2_8, tr2_2_9]).all _ = true
    simp only [List.zip, List.zipWith, List.all_cons, List.all_nil, Bool.and_true, tr2_2_1_ok, tr2_2_2_ok, tr2_2_3_ok, tr2_2_4_ok, tr2_2_5_ok, tr2_2_6_ok, tr2_2_7_ok, tr2_2_8_ok, tr2_2_9_ok]
  rw [hpre, hlen, hall]; rfl

def iter2 : IterStepR7 := { runs := runs2, nextRuns := nextRuns2, kills := [ke2_1, ke2_2] }
theorem iter2_split_ok : checkRunsSplit runs2 nextRuns2 (iter2.kills.map fun ke => (ke.x0, ke.x1)) = true := by decide
theorem iter2_ok : checkIterStepR7 s1TmplsR7 smTmplsR7 S7 A7 iter2 = true := by
  unfold checkIterStepR7; dsimp only []
  rw [show checkRunsSplit iter2.runs iter2.nextRuns (iter2.kills.map fun ke => (ke.x0, ke.x1)) = true from iter2_split_ok]
  simp only [iter2, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, ke2_1_ok, ke2_2_ok]

end Erdos644.CertR7
