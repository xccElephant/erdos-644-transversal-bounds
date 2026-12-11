/-
  Erdos644/CertR7Base.lean
  Shared integer scale (S = 4096000, A = 3543040 = 173/200 * S) and minimal 9 templates
  (3 single-mask + 6 multi-mask permutations of 4 canonical templates) for Theorem 1.
-/
import Erdos644.Checker

namespace Erdos644.CertR7

def S7 : Nat := 4096000
def A7 : Nat := 3543040

def s1TmplsR7 : List (Nat × Nat × Nat) := [
  (7, 10, 12),
  (10, 7, 12),
  (10, 12, 7)
]

def smTmplsR7 : List MultiTmpl := [
  ⟨[3, 14], [5, 14], [9, 14], [2, 5, 9], [3, 4, 9], [3, 5, 8]⟩,
  ⟨[6, 12], [11], [10], [4, 10], [1, 2, 8], [2, 8]⟩,
  ⟨[11], [6, 12], [10], [1, 2, 8], [4, 10], [2, 8]⟩,
  ⟨[11], [10], [6, 12], [1, 2, 8], [2, 8], [4, 10]⟩,
  ⟨[3, 6], [3, 5], [13], [2, 5], [1, 6], [1, 4, 8]⟩,
  ⟨[3, 6], [13], [3, 5], [2, 5], [1, 4, 8], [1, 6]⟩
]

end Erdos644.CertR7
