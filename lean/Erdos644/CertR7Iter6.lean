/- Erdos644/CertR7Iter6.lean — Iteration 6 of Theorem 1 (173k/200) -/
import Erdos644.CertR7Base

namespace Erdos644.CertR7

def runs6 : List Run := [(0, 768000), (2048000, 2099200), (2150400, 4096000)]
def nextRuns6 : List Run := [(0, 563200), (2150400, 4096000)]

def tr6_1_1 : BoxTreeR7 := (.s1 0)
theorem tr6_1_1_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs6 tr6_1_1 563200 768000 0 768000 0 768000 = true := by decide
def tr6_1_2 : BoxTreeR7 := .prune
theorem tr6_1_2_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs6 tr6_1_2 563200 768000 0 768000 2048000 2099200 = true := by decide
def tr6_1_3 : BoxTreeR7 := .prune
theorem tr6_1_3_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs6 tr6_1_3 563200 768000 0 768000 2150400 4096000 = true := by decide
def tr6_1_4 : BoxTreeR7 := .prune
theorem tr6_1_4_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs6 tr6_1_4 563200 768000 2048000 2099200 0 768000 = true := by decide
def tr6_1_5 : BoxTreeR7 := .prune
theorem tr6_1_5_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs6 tr6_1_5 563200 768000 2048000 2099200 2048000 2099200 = true := by decide
def tr6_1_6 : BoxTreeR7 := .prune
theorem tr6_1_6_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs6 tr6_1_6 563200 768000 2048000 2099200 2150400 4096000 = true := by decide
def tr6_1_7 : BoxTreeR7 := .prune
theorem tr6_1_7_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs6 tr6_1_7 563200 768000 2150400 4096000 0 768000 = true := by decide
def tr6_1_8 : BoxTreeR7 := .prune
theorem tr6_1_8_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs6 tr6_1_8 563200 768000 2150400 4096000 2048000 2099200 = true := by decide
def tr6_1_9 : BoxTreeR7 := .prune
theorem tr6_1_9_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs6 tr6_1_9 563200 768000 2150400 4096000 2150400 4096000 = true := by decide
def ke6_1 : KillEntryR7 := { x0 := 563200, x1 := 768000, gn := 1, gd := 2, trees := [tr6_1_1, tr6_1_2, tr6_1_3, tr6_1_4, tr6_1_5, tr6_1_6, tr6_1_7, tr6_1_8, tr6_1_9] }
theorem ke6_1_ok : checkKillEntryR7 s1TmplsR7 smTmplsR7 S7 A7 runs6 ke6_1 = true := by
  unfold checkKillEntryR7
  dsimp only [ke6_1]
  have hpre : (decide (768000 ≤ A7) && decide (2 > 0) && decide (1 ≤ 2)) = true := by decide
  have hlen : decide (([tr6_1_1, tr6_1_2, tr6_1_3, tr6_1_4, tr6_1_5, tr6_1_6, tr6_1_7, tr6_1_8, tr6_1_9]).length = (runs6.flatMap fun rb => runs6.map fun rc => (rb, rc)).length) = true := by decide
  have hall : ((runs6.flatMap fun rb => runs6.map fun rc => (rb, rc)).zip [tr6_1_1, tr6_1_2, tr6_1_3, tr6_1_4, tr6_1_5, tr6_1_6, tr6_1_7, tr6_1_8, tr6_1_9]).all (fun pr => checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 2 S7 A7 runs6 pr.2 563200 768000 pr.1.1.1 pr.1.1.2 pr.1.2.1 pr.1.2.2) = true := by
    change ([((0, 768000), (0, 768000)), ((0, 768000), (2048000, 2099200)), ((0, 768000), (2150400, 4096000)), ((2048000, 2099200), (0, 768000)), ((2048000, 2099200), (2048000, 2099200)), ((2048000, 2099200), (2150400, 4096000)), ((2150400, 4096000), (0, 768000)), ((2150400, 4096000), (2048000, 2099200)), ((2150400, 4096000), (2150400, 4096000))].zip [tr6_1_1, tr6_1_2, tr6_1_3, tr6_1_4, tr6_1_5, tr6_1_6, tr6_1_7, tr6_1_8, tr6_1_9]).all _ = true
    simp only [List.zip, List.zipWith, List.all_cons, List.all_nil, Bool.and_true, tr6_1_1_ok, tr6_1_2_ok, tr6_1_3_ok, tr6_1_4_ok, tr6_1_5_ok, tr6_1_6_ok, tr6_1_7_ok, tr6_1_8_ok, tr6_1_9_ok]
  rw [hpre, hlen, hall]; rfl

def tr6_2_1 : BoxTreeR7 := (.split 1 384000 (.split 2 313856 (.split 1 192000 (.split 2 156928 (.split 1 96000 (.split 2 78464 (.adapt 2826624 2048000 2048000 [(.leaf 1 2 4), (.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 0), (.leaf 3 4 4), .prune]) (.adapt 2826624 1969536 2048000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])) (.split 2 78464 (.adapt 2826624 2048000 1952000 [(.leaf 1 2 4), (.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 0), (.leaf 3 4 4), .prune]) (.adapt 2826624 1969536 1952000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]))) (.split 1 96000 (.split 2 235392 (.adapt 2826624 1891072 2048000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1812608 2048000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])) (.split 2 235392 (.adapt 2826624 1891072 1952000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1812608 1952000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])))) (.split 2 156928 (.split 1 288000 (.split 2 78464 (.adapt 2826624 2048000 1856000 [(.leaf 1 2 4), (.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 0), (.leaf 3 4 4), .prune]) (.adapt 2826624 1969536 1856000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])) (.split 2 78464 (.adapt 2826624 2048000 1760000 [(.leaf 1 2 4), (.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 0), (.leaf 3 4 4), .prune]) (.adapt 2826624 1969536 1760000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]))) (.split 1 288000 (.split 2 235392 (.adapt 2826624 1891072 1856000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1812608 1856000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])) (.split 2 235392 (.adapt 2826624 1891072 1760000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1812608 1760000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]))))) (.split 1 192000 (.split 2 470784 (.split 1 96000 (.split 2 392320 (.adapt 2826624 1734144 2048000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1655680 2048000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])) (.split 2 392320 (.adapt 2826624 1734144 1952000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1655680 1952000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]))) (.split 1 96000 (.split 2 549248 (.adapt 2826624 1577216 2048000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1498752 2048000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])) (.split 2 549248 (.adapt 2826624 1577216 1952000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1498752 1952000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])))) (.split 2 470784 (.split 1 288000 (.split 2 392320 (.adapt 2826624 1734144 1856000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1655680 1856000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])) (.split 2 392320 (.adapt 2826624 1734144 1760000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1655680 1760000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]))) (.split 1 288000 (.split 2 549248 (.adapt 2826624 1577216 1856000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1498752 1856000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])) (.split 2 549248 (.adapt 2826624 1577216 1760000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1498752 1760000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])))))) (.split 2 313856 (.split 1 576000 (.split 2 156928 (.split 1 480000 (.split 2 78464 (.adapt 2826624 2048000 1664000 [(.leaf 1 2 4), (.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 0), (.leaf 3 4 4), .prune]) (.adapt 2826624 1969536 1664000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])) (.split 2 78464 (.adapt 2826624 2048000 1568000 [(.leaf 1 2 4), (.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 0), (.leaf 3 4 4), .prune]) (.adapt 2826624 1969536 1568000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]))) (.split 1 480000 (.split 2 235392 (.adapt 2826624 1891072 1664000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1812608 1664000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])) (.split 2 235392 (.adapt 2826624 1891072 1568000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1812608 1568000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])))) (.split 2 156928 (.split 1 672000 (.split 2 78464 (.adapt 2826624 2048000 1472000 [(.leaf 1 2 4), (.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 0), (.leaf 3 4 4), .prune]) (.adapt 2826624 1969536 1472000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])) (.split 2 78464 (.adapt 2826624 2048000 1376000 [(.leaf 1 2 4), (.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 0), (.leaf 3 4 4), .prune]) (.adapt 2826624 1969536 1376000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]))) (.split 1 672000 (.split 2 235392 (.adapt 2826624 1891072 1472000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1812608 1472000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])) (.split 2 235392 (.adapt 2826624 1891072 1376000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1812608 1376000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]))))) (.split 1 576000 (.split 2 470784 (.split 1 480000 (.split 2 392320 (.adapt 2826624 1734144 1664000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1655680 1664000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])) (.split 2 392320 (.adapt 2826624 1734144 1568000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1655680 1568000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]))) (.split 1 480000 (.split 2 549248 (.adapt 2826624 1577216 1664000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1498752 1664000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])) (.split 2 549248 (.adapt 2826624 1577216 1568000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1498752 1568000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])))) (.split 2 470784 (.split 1 672000 (.split 2 392320 (.adapt 2826624 1734144 1472000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1655680 1472000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])) (.split 2 392320 (.adapt 2826624 1734144 1376000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1655680 1376000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]))) (.split 1 672000 (.split 2 549248 (.adapt 2826624 1577216 1472000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1498752 1472000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])) (.split 2 549248 (.adapt 2826624 1577216 1376000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)]) (.adapt 2826624 1498752 1376000 [(.leaf 1 2 4), (.leaf 3 4 4), (.leaf 3 4 4)])))))))
theorem tr6_2_1_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 20 S7 A7 runs6 tr6_2_1 2048000 2099200 0 768000 0 768000 = true := by decide
def tr6_2_2 : BoxTreeR7 := .prune
theorem tr6_2_2_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 20 S7 A7 runs6 tr6_2_2 2048000 2099200 0 768000 2048000 2099200 = true := by decide
def tr6_2_3 : BoxTreeR7 := .prune
theorem tr6_2_3_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 20 S7 A7 runs6 tr6_2_3 2048000 2099200 0 768000 2150400 4096000 = true := by decide
def tr6_2_4 : BoxTreeR7 := .prune
theorem tr6_2_4_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 20 S7 A7 runs6 tr6_2_4 2048000 2099200 2048000 2099200 0 768000 = true := by decide
def tr6_2_5 : BoxTreeR7 := .prune
theorem tr6_2_5_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 20 S7 A7 runs6 tr6_2_5 2048000 2099200 2048000 2099200 2048000 2099200 = true := by decide
def tr6_2_6 : BoxTreeR7 := .prune
theorem tr6_2_6_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 20 S7 A7 runs6 tr6_2_6 2048000 2099200 2048000 2099200 2150400 4096000 = true := by decide
def tr6_2_7 : BoxTreeR7 := .prune
theorem tr6_2_7_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 20 S7 A7 runs6 tr6_2_7 2048000 2099200 2150400 4096000 0 768000 = true := by decide
def tr6_2_8 : BoxTreeR7 := .prune
theorem tr6_2_8_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 20 S7 A7 runs6 tr6_2_8 2048000 2099200 2150400 4096000 2048000 2099200 = true := by decide
def tr6_2_9 : BoxTreeR7 := .prune
theorem tr6_2_9_ok : checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 20 S7 A7 runs6 tr6_2_9 2048000 2099200 2150400 4096000 2150400 4096000 = true := by decide
def ke6_2 : KillEntryR7 := { x0 := 2048000, x1 := 2099200, gn := 1, gd := 20, trees := [tr6_2_1, tr6_2_2, tr6_2_3, tr6_2_4, tr6_2_5, tr6_2_6, tr6_2_7, tr6_2_8, tr6_2_9] }
theorem ke6_2_ok : checkKillEntryR7 s1TmplsR7 smTmplsR7 S7 A7 runs6 ke6_2 = true := by
  unfold checkKillEntryR7
  dsimp only [ke6_2]
  have hpre : (decide (2099200 ≤ A7) && decide (20 > 0) && decide (1 ≤ 20)) = true := by decide
  have hlen : decide (([tr6_2_1, tr6_2_2, tr6_2_3, tr6_2_4, tr6_2_5, tr6_2_6, tr6_2_7, tr6_2_8, tr6_2_9]).length = (runs6.flatMap fun rb => runs6.map fun rc => (rb, rc)).length) = true := by decide
  have hall : ((runs6.flatMap fun rb => runs6.map fun rc => (rb, rc)).zip [tr6_2_1, tr6_2_2, tr6_2_3, tr6_2_4, tr6_2_5, tr6_2_6, tr6_2_7, tr6_2_8, tr6_2_9]).all (fun pr => checkBoxTreeR7 s1TmplsR7 smTmplsR7 1 20 S7 A7 runs6 pr.2 2048000 2099200 pr.1.1.1 pr.1.1.2 pr.1.2.1 pr.1.2.2) = true := by
    change ([((0, 768000), (0, 768000)), ((0, 768000), (2048000, 2099200)), ((0, 768000), (2150400, 4096000)), ((2048000, 2099200), (0, 768000)), ((2048000, 2099200), (2048000, 2099200)), ((2048000, 2099200), (2150400, 4096000)), ((2150400, 4096000), (0, 768000)), ((2150400, 4096000), (2048000, 2099200)), ((2150400, 4096000), (2150400, 4096000))].zip [tr6_2_1, tr6_2_2, tr6_2_3, tr6_2_4, tr6_2_5, tr6_2_6, tr6_2_7, tr6_2_8, tr6_2_9]).all _ = true
    simp only [List.zip, List.zipWith, List.all_cons, List.all_nil, Bool.and_true, tr6_2_1_ok, tr6_2_2_ok, tr6_2_3_ok, tr6_2_4_ok, tr6_2_5_ok, tr6_2_6_ok, tr6_2_7_ok, tr6_2_8_ok, tr6_2_9_ok]
  rw [hpre, hlen, hall]; rfl

def iter6 : IterStepR7 := { runs := runs6, nextRuns := nextRuns6, kills := [ke6_1, ke6_2] }
theorem iter6_split_ok : checkRunsSplit runs6 nextRuns6 (iter6.kills.map fun ke => (ke.x0, ke.x1)) = true := by decide
theorem iter6_ok : checkIterStepR7 s1TmplsR7 smTmplsR7 S7 A7 iter6 = true := by
  unfold checkIterStepR7; dsimp only []
  rw [show checkRunsSplit iter6.runs iter6.nextRuns (iter6.kills.map fun ke => (ke.x0, ke.x1)) = true from iter6_split_ok]
  simp only [iter6, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, ke6_1_ok, ke6_2_ok]

end Erdos644.CertR7
