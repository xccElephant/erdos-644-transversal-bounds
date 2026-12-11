/-
  Erdos644/Main.lean
  Top-level kernel-verified theorems for Erdős Problem #644:

  Theorem 1 (`erdos644_r7` and `erdos644_r7_distinct`):
    Every k-uniform family H (k ≥ 1) with the (7, 2)-transversal property has a
    transversal of size at most ⌊173k/200⌋ + 10.

  Theorem 2 (`erdos644_r8` and `erdos644_r8_distinct`):
    Every k-uniform family H (k ≥ 1) with the (8, 2)-transversal property (every ≤ 8 edges
    has a 2-transversal) has a transversal of size at most ⌊21k/25⌋ + 2.
    Under the strictly-distinct-8-edges convention, H has a transversal of size at most
    max(7, ⌊21k/25⌋ + 2) (which equals ⌊21k/25⌋ + 2 for all k ≥ 6, and is ≤ ⌊21k/25⌋ + 7 for all k ≥ 1).
-/
import Erdos644.CertR8
import Erdos644.CertR7Iter1
import Erdos644.CertR7Iter2
import Erdos644.CertR7Iter3
import Erdos644.CertR7Iter4
import Erdos644.CertR7Iter5
import Erdos644.CertR7Iter6
import Erdos644.CertR7Iter7

namespace Erdos644

/-! ### Theorem 1: f(k, 7) ≤ ⌊173k/200⌋ + 10 for all k ≥ 1 -/

private theorem r7_avoid_contradiction {α : Type} [DecidableEq α]
    {H : List α → Prop} {k : Nat}
    (hk : k ≥ 1) (hu : IsKUniform H k) (hprop : HasProp2 H 7)
    (havoid : Avoidable H (173 * k / 200 + 10)) : False := by
  have hdiv_eq : CertR7.A7 * k / CertR7.S7 = 173 * k / 200 := by
    have h1 : CertR7.A7 * k = 20480 * (173 * k) := by
      simp only [CertR7.A7]; omega
    have h2 : CertR7.S7 = 20480 * 200 := rfl
    rw [h1, h2, Nat.mul_div_mul_left (173 * k) 200 (by omega)]
  have havoid' : Avoidable H (CertR7.A7 * k / CertR7.S7 + 10) := by
    rw [hdiv_eq]; exact havoid
  have hAS : CertR7.A7 < CertR7.S7 := by decide
  have h0 : ∀ E F, H E → H F → InRuns CertR7.iter1.runs (interL E F).length k CertR7.S7 :=
    inRuns_initial hu
  have h1 := checkIterStepR7_sound hk hAS hu hprop havoid' h0 CertR7.iter1_ok
  have h2 := checkIterStepR7_sound hk hAS hu hprop havoid' h1 CertR7.iter2_ok
  have h3 := checkIterStepR7_sound hk hAS hu hprop havoid' h2 CertR7.iter3_ok
  have h4 := checkIterStepR7_sound hk hAS hu hprop havoid' h3 CertR7.iter4_ok
  have h5 := checkIterStepR7_sound hk hAS hu hprop havoid' h4 CertR7.iter5_ok
  have h6 := checkIterStepR7_sound hk hAS hu hprop havoid' h5 CertR7.iter6_ok
  have h7 := checkIterStepR7_sound hk hAS hu hprop havoid' h6 CertR7.iter7_ok
  -- iter7.nextRuns = [(0, 358400), (2150400, 4096000)] = [0, 7/80] ∪ [21/40, 1]!
  have hgap : ∀ E F, H E → H F → (interL E F).length * 80 ≤ 7 * k ∨ 21 * k ≤ (interL E F).length * 40 := by
    intro E F hE hF
    obtain ⟨r, hr, hlo, hhi⟩ := h7 E F hE hF
    simp only [CertR7.iter7, CertR7.nextRuns7, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · left
      simp only [CertR7.S7] at hhi
      omega
    · right
      simp only [CertR7.S7] at hlo
      omega
  exact case4_r7_contradiction hk hu hprop havoid hgap

/-- **Theorem 1 (at-most-7 edges convention)**:
    For every `k ≥ 1`, every `k`-uniform family `H` with property `(7, 2)` admits a
    transversal of size at most `⌊173k/200⌋ + 10`. -/
theorem erdos644_r7 {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
    (hk : k ≥ 1) (hu : IsKUniform H k) (hprop : HasProp2 H 7) :
    ∃ T : List α, IsTransversal H T ∧ T.length ≤ 173 * k / 200 + 10 := by
  rcases exists_transversal_or_avoidable H (173 * k / 200 + 10) with hT | havoid
  · exact hT
  · exact False.elim (r7_avoid_contradiction hk hu hprop havoid)

/-- **Theorem 1 (strictly-7-distinct-edges convention)**:
    For every `k ≥ 1`, every `k`-uniform family `H` in which every 7 distinct edges admit a
    2-transversal has a transversal of size at most `⌊173k/200⌋ + 10`. -/
theorem erdos644_r7_distinct {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
    (hk : k ≥ 1) (hu : IsKUniform H k) (hdist : HasProp2Distinct H 7) :
    ∃ T : List α, IsTransversal H T ∧ T.length ≤ 173 * k / 200 + 10 := by
  rcases exists_transversal_or_avoidable H (173 * k / 200 + 10) with hT | havoid
  · exact hT
  · have hprop := hasProp2_of_distinct_and_avoidable hk hu hdist havoid (by omega)
    exact False.elim (r7_avoid_contradiction hk hu hprop havoid)

/-! ### Theorem 2: f(k, 8) ≤ ⌊21k/25⌋ + 2 for all k ≥ 1 -/

private theorem r8_avoid_contradiction {α : Type} [DecidableEq α]
    {H : List α → Prop} {k : Nat}
    (hk : k ≥ 1) (hu : IsKUniform H k) (hprop : HasProp2 H 8)
    (havoid : Avoidable H (21 * k / 25 + 2)) : False := by
  have hdiv_eq : CertR8.A8 * k / CertR8.S8 = 21 * k / 25 := by
    have h1 : CertR8.A8 * k = 960 * (21 * k) := by
      simp only [CertR8.A8]; omega
    have h2 : CertR8.S8 = 960 * 25 := rfl
    rw [h1, h2, Nat.mul_div_mul_left (21 * k) 25 (by omega)]
  have havoid' : Avoidable H (CertR8.A8 * k / CertR8.S8 + 2) := by
    rw [hdiv_eq]; exact havoid
  have hAS : CertR8.A8 < CertR8.S8 := by decide
  have h0 : ∀ E F, H E → H F → InRuns CertR8.iter1.runs (interL E F).length k CertR8.S8 :=
    inRuns_initial hu
  have h1 := checkIterStepR8_sound hk hAS hu hprop havoid' h0 CertR8.iter1_ok
  have h2 := checkIterStepR8_sound hk hAS hu hprop havoid' h1 CertR8.iter2_ok
  have h3 := checkIterStepR8_sound hk hAS hu hprop havoid' h2 CertR8.iter3_ok
  have h4 := checkIterStepR8_sound hk hAS hu hprop havoid' h3 CertR8.iter4_ok
  -- iter4.nextRuns = [(13600, 24000)] = [17/30, 1]!
  have hgap : ∀ E F, H E → H F → 17 * k ≤ (interL E F).length * 30 := by
    intro E F hE hF
    obtain ⟨r, hr, hlo, _⟩ := h4 E F hE hF
    simp only [CertR8.iter4, CertR8.nextRuns4, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    simp only [CertR8.S8] at hlo
    omega
  have hfit : k - divCeil (17 * k) 30 + 1 ≤ 21 * k / 25 + 2 := by
    have hge := le_divCeil_mul (a := 17 * k) (b := 30) (by omega)
    omega
  exact direct_closure_contradiction (S := 30) (y_min := 17) hk (by omega) (by omega) (by omega)
    hu havoid hgap hfit

/-- **Theorem 2 (at-most-8 edges convention)**:
    For every `k ≥ 1`, every `k`-uniform family `H` with property `(8, 2)` admits a
    transversal of size at most `⌊21k/25⌋ + 2`. -/
theorem erdos644_r8 {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
    (hk : k ≥ 1) (hu : IsKUniform H k) (hprop : HasProp2 H 8) :
    ∃ T : List α, IsTransversal H T ∧ T.length ≤ 21 * k / 25 + 2 := by
  rcases exists_transversal_or_avoidable H (21 * k / 25 + 2) with hT | havoid
  · exact hT
  · exact False.elim (r8_avoid_contradiction hk hu hprop havoid)

/-- **Theorem 2 (strictly-8-distinct-edges convention)**:
    For every `k ≥ 1`, every `k`-uniform family `H` in which every 8 distinct edges admit a
    2-transversal has a transversal of size at most `max 7 (⌊21k/25⌋ + 2)`
    (which equals `⌊21k/25⌋ + 2` for all `k ≥ 6`). -/
theorem erdos644_r8_distinct {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
    (hk : k ≥ 1) (hu : IsKUniform H k) (hdist : HasProp2Distinct H 8) :
    ∃ T : List α, IsTransversal H T ∧ T.length ≤ max 7 (21 * k / 25 + 2) := by
  rcases exists_transversal_or_avoidable H (max 7 (21 * k / 25 + 2)) with hT | havoid
  · exact hT
  · have hprop := hasProp2_of_distinct_and_avoidable hk hu hdist havoid (by omega)
    exact False.elim (r8_avoid_contradiction hk hu hprop (avoid_of_le havoid (Nat.le_max_right _ _)))

end Erdos644
