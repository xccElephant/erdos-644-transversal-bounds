/-
  Erdos644/Checker.lean
  Pure-Nat reflection checkers and soundness proofs for:
  - Theorem 2 (r = 8, B = 5): single-mask 5-bin static box trees + iteration bootstrap
  - Theorem 1 (r = 7, B = 4): single-mask + multi-mask primal + 2D adaptive Move 1 box trees + bootstrap
-/
import Erdos644.AdaptiveAndCase4

namespace Erdos644

/-! ### 1. Exact Nat Polytope Tightening & Soundness -/

def tightenBox (x0 x1 b0 b1 c0 c1 gn gd S A : Nat) : Option (Nat × Nat × Nat × Nat × Nat × Nat) :=
  if x0 + b0 > S || x0 + c0 > S || b0 + c0 > S then none
  else if (gd - gn) * x0 + gd * b0 > gd * S - gn * A then none
  else if gn * x0 + gd * c0 > gd * S - (gd - gn) * A then none
  else if x0 + b0 + c0 > 2 * S - A then none
  else
    let b1_g := divCeil (gd * S - gn * A - (gd - gn) * x0) gd
    let c1_g := divCeil (gd * S - (gd - gn) * A - gn * x0) gd
    let b1' := min b1 (min (S - x0) (min (S - c0) (min b1_g (2 * S - A - x0 - c0))))
    let c1' := min c1 (min (S - x0) (min (S - b0) (min c1_g (2 * S - A - x0 - b0))))
    let x1' := min x1 (min (S - b0) (min (S - c0) (2 * S - A - b0 - c0)))
    if b1' < b0 || c1' < c0 || x1' < x0 then none
    else some (x0, x1', b0, b1', c0, c1')

theorem tightenBox_sound {x0 x1 b0 b1 c0 c1 gn gd S A k x b c : Nat}
    (hk : k > 0) (hgd : gd > 0)
    (hx0 : x0 * k ≤ x * S) (hx1 : x * S ≤ x1 * k)
    (hb0 : b0 * k ≤ b * S) (hb1 : b * S ≤ b1 * k)
    (hc0 : c0 * k ≤ c * S) (hc1 : c * S ≤ c1 * k)
    (hxb : x + b ≤ k) (hxc : x + c ≤ k) (hbc : b + c ≤ k)
    (hb_poly : (gd - gn) * (x * S) + gd * (b * S) ≤ (gd * S - gn * A) * k)
    (hc_poly : gn * (x * S) + gd * (c * S) ≤ (gd * S - (gd - gn) * A) * k)
    (hsum_poly : x * S + b * S + c * S ≤ (2 * S - A) * k) :
    ∃ x0' x1' b0' b1' c0' c1',
      tightenBox x0 x1 b0 b1 c0 c1 gn gd S A = some (x0', x1', b0', b1', c0', c1') ∧
      x0' * k ≤ x * S ∧ x * S ≤ x1' * k ∧
      b0' * k ≤ b * S ∧ b * S ≤ b1' * k ∧
      c0' * k ≤ c * S ∧ c * S ≤ c1' * k := by
  have hxb_le : x0 + b0 ≤ S := by
    have h1 : (x0 + b0) * k ≤ (x + b) * S := by rw [Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add hx0 hb0
    have h2 : (x + b) * S ≤ S * k := by rw [Nat.mul_comm S k]; exact Nat.mul_le_mul_right S hxb
    exact nat_le_of_mul_le_mul_right (Nat.le_trans h1 h2) hk
  have hxc_le : x0 + c0 ≤ S := by
    have h1 : (x0 + c0) * k ≤ (x + c) * S := by rw [Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add hx0 hc0
    have h2 : (x + c) * S ≤ S * k := by rw [Nat.mul_comm S k]; exact Nat.mul_le_mul_right S hxc
    exact nat_le_of_mul_le_mul_right (Nat.le_trans h1 h2) hk
  have hbc_le : b0 + c0 ≤ S := by
    have h1 : (b0 + c0) * k ≤ (b + c) * S := by rw [Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add hb0 hc0
    have h2 : (b + c) * S ≤ S * k := by rw [Nat.mul_comm S k]; exact Nat.mul_le_mul_right S hbc
    exact nat_le_of_mul_le_mul_right (Nat.le_trans h1 h2) hk
  have hb_p_le : (gd - gn) * x0 + gd * b0 ≤ gd * S - gn * A := by
    have h1 : ((gd - gn) * x0 + gd * b0) * k ≤ (gd - gn) * (x * S) + gd * (b * S) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hx0) (Nat.mul_le_mul_left _ hb0)
    exact nat_le_of_mul_le_mul_right (Nat.le_trans h1 hb_poly) hk
  have hc_p_le : gn * x0 + gd * c0 ≤ gd * S - (gd - gn) * A := by
    have h1 : (gn * x0 + gd * c0) * k ≤ gn * (x * S) + gd * (c * S) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hx0) (Nat.mul_le_mul_left _ hc0)
    exact nat_le_of_mul_le_mul_right (Nat.le_trans h1 hc_poly) hk
  have hsum_p_le : x0 + b0 + c0 ≤ 2 * S - A := by
    have h1 : (x0 + b0 + c0) * k ≤ x * S + b * S + c * S := by
      simp only [Nat.add_mul]; exact Nat.add_le_add (Nat.add_le_add hx0 hb0) hc0
    exact nat_le_of_mul_le_mul_right (Nat.le_trans h1 hsum_poly) hk
  -- Upper bounds on b, c, x
  have hb_Sx0 : b * S ≤ (S - x0) * k := by
    have h1 : x0 * k + b * S ≤ S * k := by
      have : (x + b) * S ≤ S * k := by rw [Nat.mul_comm S k]; exact Nat.mul_le_mul_right S hxb
      rw [Nat.add_mul] at this; omega
    have h2 : (S - x0) * k = S * k - x0 * k := Nat.mul_sub_right_distrib S x0 k
    omega
  have hb_Sc0 : b * S ≤ (S - c0) * k := by
    have h1 : c0 * k + b * S ≤ S * k := by
      have : (b + c) * S ≤ S * k := by rw [Nat.mul_comm S k]; exact Nat.mul_le_mul_right S hbc
      rw [Nat.add_mul] at this; omega
    have h2 : (S - c0) * k = S * k - c0 * k := Nat.mul_sub_right_distrib S c0 k
    omega
  have hb_g : b * S ≤ divCeil (gd * S - gn * A - (gd - gn) * x0) gd * k := by
    have h1 : gd * (b * S) ≤ (gd * S - gn * A - (gd - gn) * x0) * k := by
      have h2 : (gd - gn) * (x0 * k) ≤ (gd - gn) * (x * S) := Nat.mul_le_mul_left _ hx0
      have h3 : (gd * S - gn * A - (gd - gn) * x0) * k =
          (gd * S - gn * A) * k - (gd - gn) * (x0 * k) := by
        rw [Nat.mul_sub_right_distrib, Nat.mul_assoc]
      omega
    have h2 : (gd * S - gn * A - (gd - gn) * x0) * k ≤
        divCeil (gd * S - gn * A - (gd - gn) * x0) gd * gd * k :=
      Nat.mul_le_mul_right k (le_divCeil_mul hgd)
    have h3 : divCeil (gd * S - gn * A - (gd - gn) * x0) gd * gd * k =
        gd * (divCeil (gd * S - gn * A - (gd - gn) * x0) gd * k) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    exact Nat.le_of_mul_le_mul_left (by rw [← h3]; exact Nat.le_trans h1 h2) hgd
  have hb_sum : b * S ≤ (2 * S - A - x0 - c0) * k := by
    have h1 : (2 * S - A - x0 - c0) * k = (2 * S - A) * k - x0 * k - c0 * k := by
      rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib]
    omega
  have hc_Sx0 : c * S ≤ (S - x0) * k := by
    have h1 : x0 * k + c * S ≤ S * k := by
      have : (x + c) * S ≤ S * k := by rw [Nat.mul_comm S k]; exact Nat.mul_le_mul_right S hxc
      rw [Nat.add_mul] at this; omega
    have h2 : (S - x0) * k = S * k - x0 * k := Nat.mul_sub_right_distrib S x0 k
    omega
  have hc_Sb0 : c * S ≤ (S - b0) * k := by
    have h1 : b0 * k + c * S ≤ S * k := by
      have : (b + c) * S ≤ S * k := by rw [Nat.mul_comm S k]; exact Nat.mul_le_mul_right S hbc
      rw [Nat.add_mul] at this; omega
    have h2 : (S - b0) * k = S * k - b0 * k := Nat.mul_sub_right_distrib S b0 k
    omega
  have hc_g : c * S ≤ divCeil (gd * S - (gd - gn) * A - gn * x0) gd * k := by
    have h1 : gd * (c * S) ≤ (gd * S - (gd - gn) * A - gn * x0) * k := by
      have h2 : gn * (x0 * k) ≤ gn * (x * S) := Nat.mul_le_mul_left _ hx0
      have h3 : (gd * S - (gd - gn) * A - gn * x0) * k =
          (gd * S - (gd - gn) * A) * k - gn * (x0 * k) := by
        rw [Nat.mul_sub_right_distrib, Nat.mul_assoc]
      omega
    have h2 : (gd * S - (gd - gn) * A - gn * x0) * k ≤
        divCeil (gd * S - (gd - gn) * A - gn * x0) gd * gd * k :=
      Nat.mul_le_mul_right k (le_divCeil_mul hgd)
    have h3 : divCeil (gd * S - (gd - gn) * A - gn * x0) gd * gd * k =
        gd * (divCeil (gd * S - (gd - gn) * A - gn * x0) gd * k) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    exact Nat.le_of_mul_le_mul_left (by rw [← h3]; exact Nat.le_trans h1 h2) hgd
  have hc_sum : c * S ≤ (2 * S - A - x0 - b0) * k := by
    have h1 : (2 * S - A - x0 - b0) * k = (2 * S - A) * k - x0 * k - b0 * k := by
      rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib]
    omega
  have hx_Sb0 : x * S ≤ (S - b0) * k := by
    have h1 : b0 * k + x * S ≤ S * k := by
      have : (x + b) * S ≤ S * k := by rw [Nat.mul_comm S k]; exact Nat.mul_le_mul_right S hxb
      rw [Nat.add_mul] at this; omega
    have h2 : (S - b0) * k = S * k - b0 * k := Nat.mul_sub_right_distrib S b0 k
    omega
  have hx_Sc0 : x * S ≤ (S - c0) * k := by
    have h1 : c0 * k + x * S ≤ S * k := by
      have : (x + c) * S ≤ S * k := by rw [Nat.mul_comm S k]; exact Nat.mul_le_mul_right S hxc
      rw [Nat.add_mul] at this; omega
    have h2 : (S - c0) * k = S * k - c0 * k := Nat.mul_sub_right_distrib S c0 k
    omega
  have hx_sum : x * S ≤ (2 * S - A - b0 - c0) * k := by
    have h1 : (2 * S - A - b0 - c0) * k = (2 * S - A) * k - b0 * k - c0 * k := by
      rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib]
    omega
  let b1_g := divCeil (gd * S - gn * A - (gd - gn) * x0) gd
  let c1_g := divCeil (gd * S - (gd - gn) * A - gn * x0) gd
  let b1' := min b1 (min (S - x0) (min (S - c0) (min b1_g (2 * S - A - x0 - c0))))
  let c1' := min c1 (min (S - x0) (min (S - b0) (min c1_g (2 * S - A - x0 - b0))))
  let x1' := min x1 (min (S - b0) (min (S - c0) (2 * S - A - b0 - c0)))
  have hmin_le : ∀ {p q r : Nat}, p ≤ q * k → p ≤ r * k → p ≤ min q r * k := by
    intro p q r hq hr
    by_cases h : q ≤ r
    · rw [Nat.min_eq_left h]; exact hq
    · rw [Nat.min_eq_right (Nat.le_of_not_le h)]; exact hr
  have hb1'_le : b * S ≤ b1' * k :=
    hmin_le hb1 (hmin_le hb_Sx0 (hmin_le hb_Sc0 (hmin_le hb_g hb_sum)))
  have hc1'_le : c * S ≤ c1' * k :=
    hmin_le hc1 (hmin_le hc_Sx0 (hmin_le hc_Sb0 (hmin_le hc_g hc_sum)))
  have hx1'_le : x * S ≤ x1' * k :=
    hmin_le hx1 (hmin_le hx_Sb0 (hmin_le hx_Sc0 hx_sum))
  have hb_ok : ¬ (b1' < b0) := by
    have := nat_le_of_mul_le_mul_right (Nat.le_trans hb0 hb1'_le) hk; omega
  have hc_ok : ¬ (c1' < c0) := by
    have := nat_le_of_mul_le_mul_right (Nat.le_trans hc0 hc1'_le) hk; omega
  have hx_ok : ¬ (x1' < x0) := by
    have := nat_le_of_mul_le_mul_right (Nat.le_trans hx0 hx1'_le) hk; omega
  refine ⟨x0, x1', b0, b1', c0, c1', ?_, hx0, hx1'_le, hb0, hb1'_le, hc0, hc1'_le⟩
  unfold tightenBox
  have hcond1 : (x0 + b0 > S || x0 + c0 > S || b0 + c0 > S) = false := by
    have h1 : ¬ (x0 + b0 > S) := by omega
    have h2 : ¬ (x0 + c0 > S) := by omega
    have h3 : ¬ (b0 + c0 > S) := by omega
    simp [h1, h2, h3]
  have hcond2 : ¬ ((gd - gn) * x0 + gd * b0 > gd * S - gn * A) := by omega
  have hcond3 : ¬ (gn * x0 + gd * c0 > gd * S - (gd - gn) * A) := by omega
  have hcond4 : ¬ (x0 + b0 + c0 > 2 * S - A) := by omega
  have hcond5 : (b1' < b0 || c1' < c0 || x1' < x0) = false := by
    simp [hb_ok, hc_ok, hx_ok]
  simp only [hcond1, Bool.false_eq_true, ↓reduceIte, hcond2, hcond3, hcond4]
  change (if (b1' < b0 || c1' < c0 || x1' < x0) = true then none else some (x0, x1', b0, b1', c0, c1')) = _
  simp [hcond5]

/-! ### 2. Interval Coverage Check & Soundness -/

/-- Check that `[lo, hi]` is covered by a list of intervals `pieces` (in order, advancing `cur`). -/
def isCoveredFrom (cur hi : Nat) : List Run → Bool
  | [] => decide (hi ≤ cur)
  | (u, v) :: rest =>
    if u ≤ cur then isCoveredFrom (max cur v) hi rest
    else isCoveredFrom cur hi rest

theorem isCoveredFrom_sound {val k S : Nat} (cur hi : Nat) (pieces : List Run)
    (hlo : cur * k ≤ val * S) (hhi : val * S ≤ hi * k)
    (hcov : isCoveredFrom cur hi pieces = true) :
    val * S ≤ cur * k ∨ ∃ r, r ∈ pieces ∧ r.1 * k ≤ val * S ∧ val * S ≤ r.2 * k := by
  induction pieces generalizing cur with
  | nil =>
    simp only [isCoveredFrom, decide_eq_true_eq] at hcov
    exact Or.inl (Nat.le_trans hhi (Nat.mul_le_mul_right k hcov))
  | cons r rest ih =>
    rcases r with ⟨u, v⟩
    simp only [isCoveredFrom] at hcov
    split at hcov
    · rename_i huc
      by_cases hv : val * S ≤ v * k
      · right
        exact ⟨(u, v), by simp, Nat.le_trans (Nat.mul_le_mul_right k huc) hlo, hv⟩
      · have hgt : v * k ≤ val * S := Nat.le_of_lt (Nat.lt_of_not_ge hv)
        have hmax : max cur v * k ≤ val * S := by
          by_cases hcv : cur ≤ v
          · rw [Nat.max_eq_right hcv]; exact hgt
          · rw [Nat.max_eq_left (Nat.le_of_not_le hcv)]; exact hlo
        rcases ih (max cur v) hmax hcov with hle | ⟨r', hr', h1, h2⟩
        · by_cases hcv : cur ≤ v
          · rw [Nat.max_eq_right hcv] at hle; exact False.elim (hv hle)
          · rw [Nat.max_eq_left (Nat.le_of_not_le hcv)] at hle; exact Or.inl hle
        · exact Or.inr ⟨r', by simp [hr'], h1, h2⟩
    · rcases ih cur hlo hcov with hle | ⟨r', hr', h1, h2⟩
      · exact Or.inl hle
      · exact Or.inr ⟨r', by simp [hr'], h1, h2⟩

/-! ### 3. Bulletproof Interval Coverage (handles exact boundary `val * S = a * k` too!) -/

def checkIntervalCovered (lo hi : Nat) (pieces : List Run) : Bool :=
  pieces.any (fun r => decide (r.1 ≤ lo) && decide (lo ≤ r.2)) &&
  isCoveredFrom lo hi pieces

theorem checkIntervalCovered_sound {val k S lo hi : Nat} {pieces : List Run}
    (hlo : lo * k ≤ val * S) (hhi : val * S ≤ hi * k)
    (hcov : checkIntervalCovered lo hi pieces = true) :
    InRuns pieces val k S := by
  simp only [checkIntervalCovered, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with ⟨⟨r0, hr0, h0l, h0h⟩, hisc⟩
  rcases isCoveredFrom_sound lo hi pieces hlo hhi hisc with hle | ⟨r, hr, h1, h2⟩
  · exact ⟨r0, hr0, Nat.le_trans (Nat.mul_le_mul_right k h0l) hlo,
      Nat.le_trans hle (Nat.mul_le_mul_right k h0h)⟩
  · exact ⟨r, hr, h1, h2⟩

def insertRun (r : Run) : List Run → List Run
  | [] => [r]
  | x :: xs => if r.1 ≤ x.1 then r :: x :: xs else x :: insertRun r xs

def sortRuns : List Run → List Run
  | [] => []
  | x :: xs => insertRun x (sortRuns xs)

private theorem mem_insertRun {a r : Run} {l : List Run} :
    a ∈ insertRun r l ↔ a = r ∨ a ∈ l := by
  induction l with
  | nil => simp [insertRun]
  | cons x xs ih =>
    simp only [insertRun]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      exact ⟨fun h => h.elim (fun e => Or.inr (Or.inl e)) (fun o => o.elim Or.inl (fun m => Or.inr (Or.inr m))),
        fun h => h.elim (fun e => Or.inr (Or.inl e)) (fun o => o.elim Or.inl (fun m => Or.inr (Or.inr m)))⟩

private theorem mem_sortRuns {a : Run} {l : List Run} :
    a ∈ sortRuns l ↔ a ∈ l := by
  induction l with
  | nil => simp [sortRuns]
  | cons x xs ih =>
    simp only [sortRuns, mem_insertRun, List.mem_cons, ih]

def checkRunsSplit (runs nextRuns killedRuns : List Run) : Bool :=
  let pieces := sortRuns (nextRuns ++ killedRuns)
  runs.all (fun r => checkIntervalCovered r.1 r.2 pieces)

theorem checkRunsSplit_sound {val k S : Nat} {runs nextRuns killedRuns : List Run}
    (hin : InRuns runs val k S)
    (hcov : checkRunsSplit runs nextRuns killedRuns = true) :
    InRuns nextRuns val k S ∨ InRuns killedRuns val k S := by
  simp only [checkRunsSplit, List.all_eq_true] at hcov
  obtain ⟨⟨a, b⟩, hmem, hlo, hhi⟩ := hin
  obtain ⟨r, hr, h1, h2⟩ := checkIntervalCovered_sound hlo hhi (hcov (a, b) hmem)
  rw [mem_sortRuns, List.mem_append] at hr
  rcases hr with hn | hk
  · exact Or.inl ⟨r, hn, h1, h2⟩
  · exact Or.inr ⟨r, hk, h1, h2⟩

/-! ### 4. Unified BoxTree & Iteration Step Checkers for `r = 8` and `r = 7` -/

inductive BoxTreeR8 where
  | prune
  | s1 (tid : Nat)
  | split (axis : Nat) (mid : Nat) (left right : BoxTreeR8)

def checkBoxTreeR8 (tmpls : List (Nat × Nat × Nat)) (gn gd S A : Nat) :
    BoxTreeR8 → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | .prune, x0, x1, b0, b1, c0, c1 =>
    (tightenBox x0 x1 b0 b1 c0 c1 gn gd S A).isNone
  | .s1 tid, x0, x1, b0, b1, c0, c1 =>
    match tightenBox x0 x1 b0 b1 c0 c1 gn gd S A with
    | none => true
    | some (x0', x1', b0', b1', c0', c1') =>
      match tmpls.getD tid (0, 0, 0) with
      | (m0, m1, m2) => checkSingleMaskBox 5 m0 m1 m2 x0' x1' b0' b1' c0' c1' S A
  | .split axis mid left right, x0, x1, b0, b1, c0, c1 =>
    match tightenBox x0 x1 b0 b1 c0 c1 gn gd S A with
    | none => true
    | some (x0', x1', b0', b1', c0', c1') =>
      if axis == 0 then
        decide (x0' < mid) && decide (mid < x1') &&
        checkBoxTreeR8 tmpls gn gd S A left x0' mid b0' b1' c0' c1' &&
        checkBoxTreeR8 tmpls gn gd S A right mid x1' b0' b1' c0' c1'
      else if axis == 1 then
        decide (b0' < mid) && decide (mid < b1') &&
        checkBoxTreeR8 tmpls gn gd S A left x0' x1' b0' mid c0' c1' &&
        checkBoxTreeR8 tmpls gn gd S A right x0' x1' mid b1' c0' c1'
      else
        decide (c0' < mid) && decide (mid < c1') &&
        checkBoxTreeR8 tmpls gn gd S A left x0' x1' b0' b1' c0' mid &&
        checkBoxTreeR8 tmpls gn gd S A right x0' x1' b0' b1' mid c1'

theorem checkBoxTreeR8_sound {α : Type} [DecidableEq α]
    {H : List α → Prop} {k S A gn gd : Nat} {tmpls : List (Nat × Nat × Nat)}
    (hk : k > 0) (hgd : gd > 0) (hAS : A < S)
    (hu : IsKUniform H k) (hprop : HasProp2 H 8)
    (havoid : Avoidable H (A * k / S + 2))
    (g : GoodTriple H k)
    (hb_poly : (gd - gn) * (g.P0.length * S) + gd * (g.P1.length * S) ≤ (gd * S - gn * A) * k)
    (hc_poly : gn * (g.P0.length * S) + gd * (g.P2.length * S) ≤ (gd * S - (gd - gn) * A) * k)
    (hsum_poly : g.P0.length * S + g.P1.length * S + g.P2.length * S ≤ (2 * S - A) * k) :
    ∀ (tr : BoxTreeR8) (x0 x1 b0 b1 c0 c1 : Nat),
      x0 * k ≤ g.P0.length * S → g.P0.length * S ≤ x1 * k →
      b0 * k ≤ g.P1.length * S → g.P1.length * S ≤ b1 * k →
      c0 * k ≤ g.P2.length * S → g.P2.length * S ≤ c1 * k →
      checkBoxTreeR8 tmpls gn gd S A tr x0 x1 b0 b1 c0 c1 = true → False := by
  have hS : S > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) hAS
  have hxb : g.P0.length + g.P1.length ≤ k := by have := g.len_P0_add_P1_add_Q2 hu; omega
  have hxc : g.P0.length + g.P2.length ≤ k := by have := g.len_P0_add_P2_add_Q1 hu; omega
  have hbc : g.P1.length + g.P2.length ≤ k := by have := g.len_P1_add_P2_add_Q0 hu; omega
  intro tr
  induction tr with
  | prune =>
    intro x0 x1 b0 b1 c0 c1 hx0 hx1 hb0 hb1 hc0 hc1 hchk
    obtain ⟨_, _, _, _, _, _, hsome, _⟩ :=
      tightenBox_sound hk hgd hx0 hx1 hb0 hb1 hc0 hc1 hxb hxc hbc hb_poly hc_poly hsum_poly
    simp only [checkBoxTreeR8, hsome] at hchk
    simp at hchk
  | s1 tid =>
    intro x0 x1 b0 b1 c0 c1 hx0 hx1 hb0 hb1 hc0 hc1 hchk
    obtain ⟨x0', x1', b0', b1', c0', c1', hsome, hx0', hx1', hb0', hb1', hc0', hc1'⟩ :=
      tightenBox_sound hk hgd hx0 hx1 hb0 hb1 hc0 hc1 hxb hxc hbc hb_poly hc_poly hsum_poly
    simp only [checkBoxTreeR8, hsome] at hchk
    rcases hm : tmpls.getD tid (0, 0, 0) with ⟨m0, m1, m2⟩
    rw [hm] at hchk
    exact single_mask_static_contradiction (B := 5) hS hu hprop (avoid_of_le havoid (by omega))
      g hx0' hx1' hb0' hb1' hc0' hc1' hchk
  | split axis mid left right ihl ihr =>
    intro x0 x1 b0 b1 c0 c1 hx0 hx1 hb0 hb1 hc0 hc1 hchk
    obtain ⟨x0', x1', b0', b1', c0', c1', hsome, hx0', hx1', hb0', hb1', hc0', hc1'⟩ :=
      tightenBox_sound hk hgd hx0 hx1 hb0 hb1 hc0 hc1 hxb hxc hbc hb_poly hc_poly hsum_poly
    simp only [checkBoxTreeR8, hsome] at hchk
    split at hchk
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
      by_cases hle : g.P0.length * S ≤ mid * k
      · exact ihl x0' mid b0' b1' c0' c1' hx0' hle hb0' hb1' hc0' hc1' hL
      · exact ihr mid x1' b0' b1' c0' c1' (Nat.le_of_lt (Nat.lt_of_not_ge hle)) hx1' hb0' hb1' hc0' hc1' hR
    · split at hchk
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
        by_cases hle : g.P1.length * S ≤ mid * k
        · exact ihl x0' x1' b0' mid c0' c1' hx0' hx1' hb0' hle hc0' hc1' hL
        · exact ihr x0' x1' mid b1' c0' c1' hx0' hx1' (Nat.le_of_lt (Nat.lt_of_not_ge hle)) hb1' hc0' hc1' hR
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
        by_cases hle : g.P2.length * S ≤ mid * k
        · exact ihl x0' x1' b0' b1' c0' mid hx0' hx1' hb0' hb1' hc0' hle hL
        · exact ihr x0' x1' b0' b1' mid c1' hx0' hx1' hb0' hb1' (Nat.le_of_lt (Nat.lt_of_not_ge hle)) hc1' hR

structure KillEntryR8 where
  x0 : Nat
  x1 : Nat
  gn : Nat
  gd : Nat
  trees : List BoxTreeR8

def checkKillEntryR8 (tmpls : List (Nat × Nat × Nat)) (S A : Nat) (runs : List Run)
    (ke : KillEntryR8) : Bool :=
  decide (ke.x1 ≤ A) && decide (ke.gd > 0) && decide (ke.gn ≤ ke.gd) &&
  let pairs := runs.flatMap (fun rb => runs.map (fun rc => (rb, rc)))
  decide (ke.trees.length = pairs.length) &&
  (List.zip pairs ke.trees).all (fun pr =>
    checkBoxTreeR8 tmpls ke.gn ke.gd S A pr.2 ke.x0 ke.x1 pr.1.1.1 pr.1.1.2 pr.1.2.1 pr.1.2.2)

private theorem mem_zip_of_mem' {β γ : Type} {l1 : List β} {l2 : List γ}
    (hlen : l2.length = l1.length) {x : β} (hx : x ∈ l1) :
    ∃ y, (x, y) ∈ List.zip l1 l2 := by
  induction l1 generalizing l2 with
  | nil => simp at hx
  | cons a t ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b s =>
      simp only [List.length_cons] at hlen
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨b, by simp⟩
      · obtain ⟨y, hy⟩ := ih (l2 := s) (by omega) hx
        exact ⟨y, by simp [hy]⟩

theorem checkKillEntryR8_sound {α : Type} [DecidableEq α]
    {H : List α → Prop} {k S A : Nat} {tmpls : List (Nat × Nat × Nat)} {runs : List Run}
    {ke : KillEntryR8}
    (hk : k > 0) (hAS : A < S) (hu : IsKUniform H k) (hprop : HasProp2 H 8)
    (havoid : Avoidable H (A * k / S + 2))
    (halive : ∀ E F, H E → H F → InRuns runs (interL E F).length k S)
    (hchk : checkKillEntryR8 tmpls S A runs ke = true)
    {A1 A2 : List α} (h1 : H A1) (h2 : H A2)
    (hx0 : ke.x0 * k ≤ (interL A1 A2).length * S)
    (hx1 : (interL A1 A2).length * S ≤ ke.x1 * k) : False := by
  simp only [checkKillEntryR8, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hx1A, hgd⟩, hgn⟩, hlen, hall⟩
  have hXA : (interL A1 A2).length * S ≤ A * k := Nat.le_trans hx1 (Nat.mul_le_mul_right k hx1A)
  obtain ⟨g, hg1, hg2, hb_poly, hc_poly, hsum_poly⟩ :=
    polytope_good_triple hAS hgd hgn hu havoid h1 h2 hXA
  obtain ⟨rb, hrb_mem, hb0, hb1⟩ := halive g.A1 g.A3 g.h1 g.h3
  obtain ⟨rc, hrc_mem, hc0, hc1⟩ := halive g.A2 g.A3 g.h2 g.h3
  have hpm : (rb, rc) ∈ runs.flatMap (fun a => runs.map (fun b => (a, b))) := by
    rw [List.mem_flatMap]; exact ⟨rb, hrb_mem, List.mem_map.mpr ⟨rc, hrc_mem, rfl⟩⟩
  obtain ⟨tr, htr_zip⟩ := mem_zip_of_mem' hlen hpm
  have htr_chk := hall ((rb, rc), tr) htr_zip
  have hx0' : ke.x0 * k ≤ g.P0.length * S := by simpa [GoodTriple.P0, hg1, hg2] using hx0
  have hx1' : g.P0.length * S ≤ ke.x1 * k := by simpa [GoodTriple.P0, hg1, hg2] using hx1
  exact checkBoxTreeR8_sound hk hgd hAS hu hprop havoid g hb_poly hc_poly hsum_poly
    tr ke.x0 ke.x1 rb.1 rb.2 rc.1 rc.2 hx0' hx1' hb0 hb1 hc0 hc1 htr_chk

structure IterStepR8 where
  runs : List Run
  nextRuns : List Run
  kills : List KillEntryR8

def checkIterStepR8 (tmpls : List (Nat × Nat × Nat)) (S A : Nat) (it : IterStepR8) : Bool :=
  let killedRuns := it.kills.map (fun ke => (ke.x0, ke.x1))
  checkRunsSplit it.runs it.nextRuns killedRuns &&
  it.kills.all (fun ke => checkKillEntryR8 tmpls S A it.runs ke)

theorem checkIterStepR8_sound {α : Type} [DecidableEq α]
    {H : List α → Prop} {k S A : Nat} {tmpls : List (Nat × Nat × Nat)} {it : IterStepR8}
    (hk : k > 0) (hAS : A < S) (hu : IsKUniform H k) (hprop : HasProp2 H 8)
    (havoid : Avoidable H (A * k / S + 2))
    (halive : ∀ E F, H E → H F → InRuns it.runs (interL E F).length k S)
    (hchk : checkIterStepR8 tmpls S A it = true) :
    ∀ E F, H E → H F → InRuns it.nextRuns (interL E F).length k S := by
  simp only [checkIterStepR8, Bool.and_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨hsplit, hkills⟩
  intro E F hE hF
  rcases checkRunsSplit_sound (halive E F hE hF) hsplit with hnext | hkilled
  · exact hnext
  · obtain ⟨r, hr_mem, hx0, hx1⟩ := hkilled
    rw [List.mem_map] at hr_mem
    obtain ⟨ke, hke_mem, rfl⟩ := hr_mem
    exact False.elim (checkKillEntryR8_sound hk hAS hu hprop havoid halive
      (hkills ke hke_mem) hE hF hx0 hx1)

/-! ### 5. Unified BoxTree & Iteration Step Checkers for `r = 7` -/

inductive BoxTreeR7 where
  | prune
  | s1 (tid : Nat)
  | sm (tid : Nat) (w8 : List CornerWeights)
  | adapt (u0 u1 u2 : Nat) (rts : List RTree)
  | split (axis : Nat) (mid : Nat) (left right : BoxTreeR7)

def checkBoxTreeR7 (s1Tmpls : List (Nat × Nat × Nat)) (smTmpls : List MultiTmpl)
    (gn gd S A : Nat) (runs : List Run) :
    BoxTreeR7 → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | .prune, x0, x1, b0, b1, c0, c1 =>
    (tightenBox x0 x1 b0 b1 c0 c1 gn gd S A).isNone
  | .s1 tid, x0, x1, b0, b1, c0, c1 =>
    match tightenBox x0 x1 b0 b1 c0 c1 gn gd S A with
    | none => true
    | some (x0', x1', b0', b1', c0', c1') =>
      match s1Tmpls.getD tid (0, 0, 0) with
      | (m0, m1, m2) => checkSingleMaskBox 4 m0 m1 m2 x0' x1' b0' b1' c0' c1' S A
  | .sm tid w8, x0, x1, b0, b1, c0, c1 =>
    match tightenBox x0 x1 b0 b1 c0 c1 gn gd S A with
    | none => true
    | some (x0', x1', b0', b1', c0', c1') =>
      checkMultiMaskBox (smTmpls.getD tid ⟨[], [], [], [], [], []⟩) w8 x0' x1' b0' b1' c0' c1' S A
  | .adapt u0 u1 u2 rts, x0, x1, b0, b1, c0, c1 =>
    match tightenBox x0 x1 b0 b1 c0 c1 gn gd S A with
    | none => true
    | some (x0', x1', b0', b1', c0', c1') =>
      checkAdaptiveBox x0' x1' b0' b1' c0' c1' S A runs u0 u1 u2 rts
  | .split axis mid left right, x0, x1, b0, b1, c0, c1 =>
    match tightenBox x0 x1 b0 b1 c0 c1 gn gd S A with
    | none => true
    | some (x0', x1', b0', b1', c0', c1') =>
      if axis == 0 then
        decide (x0' < mid) && decide (mid < x1') &&
        checkBoxTreeR7 s1Tmpls smTmpls gn gd S A runs left x0' mid b0' b1' c0' c1' &&
        checkBoxTreeR7 s1Tmpls smTmpls gn gd S A runs right mid x1' b0' b1' c0' c1'
      else if axis == 1 then
        decide (b0' < mid) && decide (mid < b1') &&
        checkBoxTreeR7 s1Tmpls smTmpls gn gd S A runs left x0' x1' b0' mid c0' c1' &&
        checkBoxTreeR7 s1Tmpls smTmpls gn gd S A runs right x0' x1' mid b1' c0' c1'
      else
        decide (c0' < mid) && decide (mid < c1') &&
        checkBoxTreeR7 s1Tmpls smTmpls gn gd S A runs left x0' x1' b0' b1' c0' mid &&
        checkBoxTreeR7 s1Tmpls smTmpls gn gd S A runs right x0' x1' b0' b1' mid c1'

theorem checkBoxTreeR7_sound {α : Type} [DecidableEq α]
    {H : List α → Prop} {k S A gn gd : Nat}
    {s1Tmpls : List (Nat × Nat × Nat)} {smTmpls : List MultiTmpl} {runs : List Run}
    (hk : k > 0) (hgd : gd > 0) (hAS : A < S)
    (hu : IsKUniform H k) (hprop : HasProp2 H 7)
    (havoid : Avoidable H (A * k / S + 10))
    (halive : ∀ E F, H E → H F → InRuns runs (interL E F).length k S)
    (g : GoodTriple H k)
    (hb_poly : (gd - gn) * (g.P0.length * S) + gd * (g.P1.length * S) ≤ (gd * S - gn * A) * k)
    (hc_poly : gn * (g.P0.length * S) + gd * (g.P2.length * S) ≤ (gd * S - (gd - gn) * A) * k)
    (hsum_poly : g.P0.length * S + g.P1.length * S + g.P2.length * S ≤ (2 * S - A) * k) :
    ∀ (tr : BoxTreeR7) (x0 x1 b0 b1 c0 c1 : Nat),
      x0 * k ≤ g.P0.length * S → g.P0.length * S ≤ x1 * k →
      b0 * k ≤ g.P1.length * S → g.P1.length * S ≤ b1 * k →
      c0 * k ≤ g.P2.length * S → g.P2.length * S ≤ c1 * k →
      checkBoxTreeR7 s1Tmpls smTmpls gn gd S A runs tr x0 x1 b0 b1 c0 c1 = true → False := by
  have hS : S > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) hAS
  have hxb : g.P0.length + g.P1.length ≤ k := by have := g.len_P0_add_P1_add_Q2 hu; omega
  have hxc : g.P0.length + g.P2.length ≤ k := by have := g.len_P0_add_P2_add_Q1 hu; omega
  have hbc : g.P1.length + g.P2.length ≤ k := by have := g.len_P1_add_P2_add_Q0 hu; omega
  intro tr
  induction tr with
  | prune =>
    intro x0 x1 b0 b1 c0 c1 hx0 hx1 hb0 hb1 hc0 hc1 hchk
    obtain ⟨_, _, _, _, _, _, hsome, _⟩ :=
      tightenBox_sound hk hgd hx0 hx1 hb0 hb1 hc0 hc1 hxb hxc hbc hb_poly hc_poly hsum_poly
    simp only [checkBoxTreeR7, hsome] at hchk
    simp at hchk
  | s1 tid =>
    intro x0 x1 b0 b1 c0 c1 hx0 hx1 hb0 hb1 hc0 hc1 hchk
    obtain ⟨x0', x1', b0', b1', c0', c1', hsome, hx0', hx1', hb0', hb1', hc0', hc1'⟩ :=
      tightenBox_sound hk hgd hx0 hx1 hb0 hb1 hc0 hc1 hxb hxc hbc hb_poly hc_poly hsum_poly
    simp only [checkBoxTreeR7, hsome] at hchk
    rcases hm : s1Tmpls.getD tid (0, 0, 0) with ⟨m0, m1, m2⟩
    rw [hm] at hchk
    exact single_mask_static_contradiction (B := 4) hS hu hprop (avoid_of_le havoid (by omega))
      g hx0' hx1' hb0' hb1' hc0' hc1' hchk
  | sm tid w8 =>
    intro x0 x1 b0 b1 c0 c1 hx0 hx1 hb0 hb1 hc0 hc1 hchk
    obtain ⟨x0', x1', b0', b1', c0', c1', hsome, hx0', hx1', hb0', hb1', hc0', hc1'⟩ :=
      tightenBox_sound hk hgd hx0 hx1 hb0 hb1 hc0 hc1 hxb hxc hbc hb_poly hc_poly hsum_poly
    simp only [checkBoxTreeR7, hsome] at hchk
    exact multi_mask_primal_contradiction (smTmpls.getD tid ⟨[], [], [], [], [], []⟩) w8 hS hu hprop
      (avoid_of_le havoid (by omega)) g hx0' hx1' hb0' hb1' hc0' hc1' hchk
  | adapt u0 u1 u2 rts =>
    intro x0 x1 b0 b1 c0 c1 hx0 hx1 hb0 hb1 hc0 hc1 hchk
    obtain ⟨x0', x1', b0', b1', c0', c1', hsome, hx0', hx1', hb0', hb1', hc0', hc1'⟩ :=
      tightenBox_sound hk hgd hx0 hx1 hb0 hb1 hc0 hc1 hxb hxc hbc hb_poly hc_poly hsum_poly
    simp only [checkBoxTreeR7, hsome] at hchk
    exact adaptive_move1_contradiction hk hS hu hprop (avoid_of_le havoid (by omega))
      halive g hx0' hx1' hb0' hb1' hc0' hc1' hchk
  | split axis mid left right ihl ihr =>
    intro x0 x1 b0 b1 c0 c1 hx0 hx1 hb0 hb1 hc0 hc1 hchk
    obtain ⟨x0', x1', b0', b1', c0', c1', hsome, hx0', hx1', hb0', hb1', hc0', hc1'⟩ :=
      tightenBox_sound hk hgd hx0 hx1 hb0 hb1 hc0 hc1 hxb hxc hbc hb_poly hc_poly hsum_poly
    simp only [checkBoxTreeR7, hsome] at hchk
    split at hchk
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
      by_cases hle : g.P0.length * S ≤ mid * k
      · exact ihl x0' mid b0' b1' c0' c1' hx0' hle hb0' hb1' hc0' hc1' hL
      · exact ihr mid x1' b0' b1' c0' c1' (Nat.le_of_lt (Nat.lt_of_not_ge hle)) hx1' hb0' hb1' hc0' hc1' hR
    · split at hchk
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
        by_cases hle : g.P1.length * S ≤ mid * k
        · exact ihl x0' x1' b0' mid c0' c1' hx0' hx1' hb0' hle hc0' hc1' hL
        · exact ihr x0' x1' mid b1' c0' c1' hx0' hx1' (Nat.le_of_lt (Nat.lt_of_not_ge hle)) hb1' hc0' hc1' hR
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
        by_cases hle : g.P2.length * S ≤ mid * k
        · exact ihl x0' x1' b0' b1' c0' mid hx0' hx1' hb0' hb1' hc0' hle hL
        · exact ihr x0' x1' b0' b1' mid c1' hx0' hx1' hb0' hb1' (Nat.le_of_lt (Nat.lt_of_not_ge hle)) hc1' hR

structure KillEntryR7 where
  x0 : Nat
  x1 : Nat
  gn : Nat
  gd : Nat
  trees : List BoxTreeR7

def checkKillEntryR7 (s1Tmpls : List (Nat × Nat × Nat)) (smTmpls : List MultiTmpl)
    (S A : Nat) (runs : List Run) (ke : KillEntryR7) : Bool :=
  decide (ke.x1 ≤ A) && decide (ke.gd > 0) && decide (ke.gn ≤ ke.gd) &&
  let pairs := runs.flatMap (fun rb => runs.map (fun rc => (rb, rc)))
  decide (ke.trees.length = pairs.length) &&
  (List.zip pairs ke.trees).all (fun pr =>
    checkBoxTreeR7 s1Tmpls smTmpls ke.gn ke.gd S A runs pr.2 ke.x0 ke.x1 pr.1.1.1 pr.1.1.2 pr.1.2.1 pr.1.2.2)

theorem checkKillEntryR7_sound {α : Type} [DecidableEq α]
    {H : List α → Prop} {k S A : Nat}
    {s1Tmpls : List (Nat × Nat × Nat)} {smTmpls : List MultiTmpl} {runs : List Run}
    {ke : KillEntryR7}
    (hk : k > 0) (hAS : A < S) (hu : IsKUniform H k) (hprop : HasProp2 H 7)
    (havoid : Avoidable H (A * k / S + 10))
    (halive : ∀ E F, H E → H F → InRuns runs (interL E F).length k S)
    (hchk : checkKillEntryR7 s1Tmpls smTmpls S A runs ke = true)
    {A1 A2 : List α} (h1 : H A1) (h2 : H A2)
    (hx0 : ke.x0 * k ≤ (interL A1 A2).length * S)
    (hx1 : (interL A1 A2).length * S ≤ ke.x1 * k) : False := by
  simp only [checkKillEntryR7, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hx1A, hgd⟩, hgn⟩, hlen, hall⟩
  have hXA : (interL A1 A2).length * S ≤ A * k := Nat.le_trans hx1 (Nat.mul_le_mul_right k hx1A)
  obtain ⟨g, hg1, hg2, hb_poly, hc_poly, hsum_poly⟩ :=
    polytope_good_triple hAS hgd hgn hu (avoid_of_le havoid (by omega)) h1 h2 hXA
  obtain ⟨rb, hrb_mem, hb0, hb1⟩ := halive g.A1 g.A3 g.h1 g.h3
  obtain ⟨rc, hrc_mem, hc0, hc1⟩ := halive g.A2 g.A3 g.h2 g.h3
  have hpm : (rb, rc) ∈ runs.flatMap (fun a => runs.map (fun b => (a, b))) := by
    rw [List.mem_flatMap]; exact ⟨rb, hrb_mem, List.mem_map.mpr ⟨rc, hrc_mem, rfl⟩⟩
  obtain ⟨tr, htr_zip⟩ := mem_zip_of_mem' hlen hpm
  have htr_chk := hall ((rb, rc), tr) htr_zip
  have hx0' : ke.x0 * k ≤ g.P0.length * S := by simpa [GoodTriple.P0, hg1, hg2] using hx0
  have hx1' : g.P0.length * S ≤ ke.x1 * k := by simpa [GoodTriple.P0, hg1, hg2] using hx1
  exact checkBoxTreeR7_sound hk hgd hAS hu hprop havoid halive g hb_poly hc_poly hsum_poly
    tr ke.x0 ke.x1 rb.1 rb.2 rc.1 rc.2 hx0' hx1' hb0 hb1 hc0 hc1 htr_chk

structure IterStepR7 where
  runs : List Run
  nextRuns : List Run
  kills : List KillEntryR7

def checkIterStepR7 (s1Tmpls : List (Nat × Nat × Nat)) (smTmpls : List MultiTmpl)
    (S A : Nat) (it : IterStepR7) : Bool :=
  let killedRuns := it.kills.map (fun ke => (ke.x0, ke.x1))
  checkRunsSplit it.runs it.nextRuns killedRuns &&
  it.kills.all (fun ke => checkKillEntryR7 s1Tmpls smTmpls S A it.runs ke)

theorem checkIterStepR7_sound {α : Type} [DecidableEq α]
    {H : List α → Prop} {k S A : Nat}
    {s1Tmpls : List (Nat × Nat × Nat)} {smTmpls : List MultiTmpl} {it : IterStepR7}
    (hk : k > 0) (hAS : A < S) (hu : IsKUniform H k) (hprop : HasProp2 H 7)
    (havoid : Avoidable H (A * k / S + 10))
    (halive : ∀ E F, H E → H F → InRuns it.runs (interL E F).length k S)
    (hchk : checkIterStepR7 s1Tmpls smTmpls S A it = true) :
    ∀ E F, H E → H F → InRuns it.nextRuns (interL E F).length k S := by
  simp only [checkIterStepR7, Bool.and_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨hsplit, hkills⟩
  intro E F hE hF
  rcases checkRunsSplit_sound (halive E F hE hF) hsplit with hnext | hkilled
  · exact hnext
  · obtain ⟨r, hr_mem, hx0, hx1⟩ := hkilled
    rw [List.mem_map] at hr_mem
    obtain ⟨ke, hke_mem, rfl⟩ := hr_mem
    exact False.elim (checkKillEntryR7_sound hk hAS hu hprop havoid halive
      (hkills ke hke_mem) hE hF hx0 hx1)

/-- Initial trivial `InRuns [(0, S)]`: every pair of edges in a `k`-uniform family has
    `0 ≤ |E ∩ F| ≤ k`, hence `0 * k ≤ |E ∩ F| * S ≤ S * k`. -/
theorem inRuns_initial {α : Type} [DecidableEq α] {H : List α → Prop} {k S : Nat}
    (hu : IsKUniform H k) : ∀ E F, H E → H F → InRuns [(0, S)] (interL E F).length k S := by
  intro E F hE _
  refine ⟨(0, S), by simp, by simp, ?_⟩
  have hle : (interL E F).length ≤ k := by
    have h1 := length_interL_add_diffL E F
    have h2 := (hu E hE).2
    omega
  rw [Nat.mul_comm S k]
  exact Nat.mul_le_mul_right S hle

end Erdos644
