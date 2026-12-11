/-
  Erdos644/AdaptiveAndCase4.lean
  Adaptive Move 1 (3-bin integer Hall flow + 2D RTree verifier),
  Case 4 (both Subcases 4a and 4b for α = 173/200, x_max = 7/80, y_min = 21/40),
  and Direct Closure (for r = 8, α = 21/25, y_min = 17/30).
-/
import Erdos644.StaticTemplates

namespace Erdos644

/-! ### 1. Surviving interval predicates & 2D Adaptive `RTree` -/

abbrev Run := Nat × Nat

def InRuns (runs : List Run) (val k S : Nat) : Prop :=
  ∃ r, r ∈ runs ∧ r.1 * k ≤ val * S ∧ val * S ≤ r.2 * k

def clipRuns (runs : List Run) (u : Nat) : List Run :=
  runs.filterMap (fun r => if r.1 ≤ u then some (r.1, min r.2 u) else none)

theorem inRuns_clipRuns {runs : List Run} {val k S u : Nat}
    (hk : k > 0) (hin : InRuns runs val k S) (hle : val * S ≤ u * k) :
    InRuns (clipRuns runs u) val k S := by
  obtain ⟨⟨lo, hi⟩, hmem, h1, h2⟩ := hin
  have hlo_le : lo ≤ u := by
    have hm : lo * k ≤ u * k := Nat.le_trans h1 hle
    exact nat_le_of_mul_le_mul_right hm hk
  refine ⟨(lo, min hi u), ?_, h1, ?_⟩
  · simp only [clipRuns, List.mem_filterMap]
    exact ⟨(lo, hi), hmem, by simp [hlo_le]⟩
  · by_cases h : hi ≤ u
    · rw [Nat.min_eq_left h]; exact h2
    · rw [Nat.min_eq_right (Nat.le_of_not_le h)]; exact hle

def maxInRunsLe (runs : List Run) (bound : Nat) : Option Nat :=
  runs.foldl (fun acc r =>
    if r.1 ≤ bound then
      let cand := min r.2 bound
      match acc with
      | none => some cand
      | some prev => some (max prev cand)
    else acc) none

theorem maxInRunsLe_spec {runs : List Run} {bound val k S : Nat}
    (hk : k > 0) (hin : InRuns runs val k S) (hle : val * S ≤ bound * k) :
    ∃ r2_hi, maxInRunsLe runs bound = some r2_hi ∧ val * S ≤ r2_hi * k := by
  -- Prove generalized foldl invariant for any initial accumulator `init`
  have hgen : ∀ (rs : List Run) (init : Option Nat),
      (∀ prev, init = some prev → ∃ res, rs.foldl (fun acc r =>
        if r.1 ≤ bound then
          let cand := min r.2 bound
          match acc with
          | none => some cand
          | some p => some (max p cand)
        else acc) init = some res ∧ prev ≤ res) ∧
      (InRuns rs val k S → ∃ res, rs.foldl (fun acc r =>
        if r.1 ≤ bound then
          let cand := min r.2 bound
          match acc with
          | none => some cand
          | some p => some (max p cand)
        else acc) init = some res ∧ val * S ≤ res * k) := by
    intro rs
    induction rs with
    | nil =>
      intro init
      refine ⟨fun prev h => ⟨prev, h, Nat.le_refl _⟩, fun ⟨r, hr, _⟩ => by simp at hr⟩
    | cons r rt ih =>
      intro init
      simp only [List.foldl_cons]
      have hstep_mono : ∀ (prev : Nat), init = some prev →
          ∃ p', (if r.1 ≤ bound then
            let cand := min r.2 bound
            match init with | none => some cand | some p => some (max p cand)
          else init) = some p' ∧ prev ≤ p' := by
        intro prev hp
        subst hp
        split
        · exact ⟨max prev (min r.2 bound), rfl, Nat.le_max_left _ _⟩
        · exact ⟨prev, rfl, Nat.le_refl _⟩
      constructor
      · intro prev hp
        obtain ⟨p', hp', hle'⟩ := hstep_mono prev hp
        obtain ⟨res, hres, hle2⟩ := (ih _).1 p' hp'
        exact ⟨res, hres, Nat.le_trans hle' hle2⟩
      · intro ⟨r0, hr0, hlo, hhi⟩
        simp only [List.mem_cons] at hr0
        rcases hr0 with rfl | hrt
        · have hr1 : r0.1 ≤ bound := nat_le_of_mul_le_mul_right (Nat.le_trans hlo hle) hk
          have hcand : val * S ≤ min r0.2 bound * k := by
            by_cases h : r0.2 ≤ bound
            · rw [Nat.min_eq_left h]; exact hhi
            · rw [Nat.min_eq_right (Nat.le_of_not_le h)]; exact hle
          cases init with
          | none =>
            simp only [hr1, ↓reduceIte]
            obtain ⟨res, hres, hle2⟩ := (ih (some (min r0.2 bound))).1 (min r0.2 bound) rfl
            exact ⟨res, hres, Nat.le_trans hcand (Nat.mul_le_mul_right k hle2)⟩
          | some prev =>
            simp only [hr1, ↓reduceIte]
            obtain ⟨res, hres, hle2⟩ := (ih (some (max prev (min r0.2 bound)))).1
              (max prev (min r0.2 bound)) rfl
            exact ⟨res, hres, Nat.le_trans hcand
              (Nat.mul_le_mul_right k (Nat.le_trans (Nat.le_max_right _ _) hle2))⟩
        · exact (ih _).2 ⟨r0, hrt, hlo, hhi⟩
  exact (hgen runs none).2 hin

/-! ### 2. 3-Bin Adaptive Hall Check & Contradiction Lemma -/

def checkHall3Nat (p0 p1 p2 r0 r1 r2 m0 m1 m2 A : Nat) : Bool :=
  let a0 := if r0 == 0 then 0 else min p0 r0
  let a1 := if r1 == 0 then 0 else min p1 r1
  let a2 := if r2 == 0 then 0 else min p2 r2
  let b0 := if r0 == 0 then 0 else max p0 r0
  let b1 := if r1 == 0 then 0 else max p1 r1
  let b2 := if r2 == 0 then 0 else max p2 r2
  let k0 := if r0 == 0 then 0 else m0
  let k1 := if r1 == 0 then 0 else m1
  let k2 := if r2 == 0 then 0 else m2
  (if r0 == 0 then true else decide (m0 > 0) && decide (m0 < 8)) &&
  (if r1 == 0 then true else decide (m1 > 0) && decide (m1 < 8)) &&
  (if r2 == 0 then true else decide (m2 > 0) && decide (m2 < 8)) &&
  checkSingleMaskHall 3 k0 k1 k2 a0 a1 a2 b0 b1 b2 A

/-- Given a good triple `(A1, A2, A3)` and a 4th edge `A4` avoiding `P0 ∪ P1 ∪ P2`,
    any valid 3-bin Hall mask triple `(m0, m1, m2)` on upper bounds `(p0, p1, p2, r0, r1, r2)`
    yields 3 avoidance sets `B2, B3, B4` of sizes `≤ A * k / S + 1`, contradicting `HasProp2 H 7`. -/
theorem adaptive_3bin_hall_contradiction {α : Type} [DecidableEq α]
    {H : List α → Prop} {k S A p0 p1 p2 r0 r1 r2 m0 m1 m2 : Nat}
    (hS : S > 0)
    (hu : IsKUniform H k) (hprop : HasProp2 H 7)
    (havoid : Avoidable H (A * k / S + 1))
    (g : GoodTriple H k)
    {A4 : List α} (h4 : H A4)
    (hA4_P0 : ∀ x, x ∈ g.P0 → x ∉ A4)
    (hA4_P1 : ∀ x, x ∈ g.P1 → x ∉ A4)
    (hA4_P2 : ∀ x, x ∈ g.P2 → x ∉ A4)
    (hp0 : g.P0.length * S ≤ p0 * k)
    (hp1 : g.P1.length * S ≤ p1 * k)
    (hp2 : g.P2.length * S ≤ p2 * k)
    (hr0 : (interL g.Q0 A4).length * S ≤ r0 * k)
    (hr1 : (interL g.Q1 A4).length * S ≤ r1 * k)
    (hr2 : (interL g.Q2 A4).length * S ≤ r2 * k)
    (hcheck : checkHall3Nat p0 p1 p2 r0 r1 r2 m0 m1 m2 A = true) : False := by
  let R0 := interL g.Q0 A4
  let R1 := interL g.Q1 A4
  let R2 := interL g.Q2 A4
  have hR0nd : R0.Nodup := nodup_interL (g.Q0_nodup hu)
  have hR1nd : R1.Nodup := nodup_interL (g.Q1_nodup hu)
  have hR2nd : R2.Nodup := nodup_interL (g.Q2_nodup hu)
  -- For each i, choose smaller set Sm_i and larger set Lg_i (empty if r_i = 0!)
  let Sm0 : List α := if r0 == 0 then [] else if g.P0.length ≤ R0.length then g.P0 else R0
  let Lg0 : List α := if r0 == 0 then [] else if g.P0.length ≤ R0.length then R0 else g.P0
  let Sm1 : List α := if r1 == 0 then [] else if g.P1.length ≤ R1.length then g.P1 else R1
  let Lg1 : List α := if r1 == 0 then [] else if g.P1.length ≤ R1.length then R1 else g.P1
  let Sm2 : List α := if r2 == 0 then [] else if g.P2.length ≤ R2.length then g.P2 else R2
  let Lg2 : List α := if r2 == 0 then [] else if g.P2.length ≤ R2.length then R2 else g.P2
  let k0 := if r0 == 0 then 0 else m0
  let k1 := if r1 == 0 then 0 else m1
  let k2 := if r2 == 0 then 0 else m2
  let a0 := if r0 == 0 then 0 else min p0 r0
  let a1 := if r1 == 0 then 0 else min p1 r1
  let a2 := if r2 == 0 then 0 else min p2 r2
  let b0 := if r0 == 0 then 0 else max p0 r0
  let b1 := if r1 == 0 then 0 else max p1 r1
  let b2 := if r2 == 0 then 0 else max p2 r2
  -- Extract checks from checkHall3Nat
  simp only [checkHall3Nat, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨hm0c, hm1c⟩, hm2c⟩, hhall⟩
  have hSm0_le : Sm0.length * S ≤ a0 * k := by
    dsimp only [Sm0, a0]
    cases hr : (r0 == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hPR
        by_cases h : p0 ≤ r0
        · rw [Nat.min_eq_left h]; exact hp0
        · rw [Nat.min_eq_right (Nat.le_of_not_le h)]
          exact Nat.le_trans (Nat.mul_le_mul_right S hPR) hr0
      · rename_i hPR
        by_cases h : p0 ≤ r0
        · rw [Nat.min_eq_left h]
          exact Nat.le_trans (Nat.mul_le_mul_right S (Nat.le_of_not_le hPR)) hp0
        · rw [Nat.min_eq_right (Nat.le_of_not_le h)]; exact hr0
    · simp
  have hLg0_le : Lg0.length * S ≤ b0 * k := by
    dsimp only [Lg0, b0]
    cases hr : (r0 == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact Nat.le_trans hr0 (Nat.mul_le_mul_right k (Nat.le_max_right p0 r0))
      · exact Nat.le_trans hp0 (Nat.mul_le_mul_right k (Nat.le_max_left p0 r0))
    · simp
  have hSm1_le : Sm1.length * S ≤ a1 * k := by
    dsimp only [Sm1, a1]
    cases hr : (r1 == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hPR
        by_cases h : p1 ≤ r1
        · rw [Nat.min_eq_left h]; exact hp1
        · rw [Nat.min_eq_right (Nat.le_of_not_le h)]
          exact Nat.le_trans (Nat.mul_le_mul_right S hPR) hr1
      · rename_i hPR
        by_cases h : p1 ≤ r1
        · rw [Nat.min_eq_left h]
          exact Nat.le_trans (Nat.mul_le_mul_right S (Nat.le_of_not_le hPR)) hp1
        · rw [Nat.min_eq_right (Nat.le_of_not_le h)]; exact hr1
    · simp
  have hLg1_le : Lg1.length * S ≤ b1 * k := by
    dsimp only [Lg1, b1]
    cases hr : (r1 == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact Nat.le_trans hr1 (Nat.mul_le_mul_right k (Nat.le_max_right p1 r1))
      · exact Nat.le_trans hp1 (Nat.mul_le_mul_right k (Nat.le_max_left p1 r1))
    · simp
  have hSm2_le : Sm2.length * S ≤ a2 * k := by
    dsimp only [Sm2, a2]
    cases hr : (r2 == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hPR
        by_cases h : p2 ≤ r2
        · rw [Nat.min_eq_left h]; exact hp2
        · rw [Nat.min_eq_right (Nat.le_of_not_le h)]
          exact Nat.le_trans (Nat.mul_le_mul_right S hPR) hr2
      · rename_i hPR
        by_cases h : p2 ≤ r2
        · rw [Nat.min_eq_left h]
          exact Nat.le_trans (Nat.mul_le_mul_right S (Nat.le_of_not_le hPR)) hp2
        · rw [Nat.min_eq_right (Nat.le_of_not_le h)]; exact hr2
    · simp
  have hLg2_le : Lg2.length * S ≤ b2 * k := by
    dsimp only [Lg2, b2]
    cases hr : (r2 == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact Nat.le_trans hr2 (Nat.mul_le_mul_right k (Nat.le_max_right p2 r2))
      · exact Nat.le_trans hp2 (Nat.mul_le_mul_right k (Nat.le_max_left p2 r2))
    · simp
  -- Unpack checkSingleMaskHall 3
  simp only [checkSingleMaskHall, Bool.and_eq_true, decide_eq_true_eq, all_range_iff] at hhall
  rcases hhall with ⟨⟨⟨⟨⟨⟨⟨hf_chk, hH0⟩, hH1⟩, hH2⟩, hH01⟩, hH02⟩, hH12⟩, hH012⟩
  let M := A * k / S + 1
  have hAk_lt_MS : A * k < M * S := by
    have hd := Nat.div_add_mod (A * k) S
    have hm := Nat.mod_lt (A * k) hS
    have hsm : M * S = S * (A * k / S) + S := by
      dsimp only [M]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (A * k / S) S]
    omega
  -- Monotonicity of fixedLoadAt and fixedLoadMask
  have hflAt_mono : ∀ j : Fin 3,
      fixedLoadAt k0 k1 k2 Sm0.length Sm1.length Sm2.length j.val * S ≤
      fixedLoadAt k0 k1 k2 a0 a1 a2 j.val * k := by
    intro j
    simp only [fixedLoadAt, Nat.add_mul]
    have e0 : (if hasBit k0 j.val then Sm0.length else 0) * S ≤ (if hasBit k0 j.val then a0 else 0) * k := by
      cases hasBit k0 j.val <;> simp [hSm0_le]
    have e1 : (if hasBit k1 j.val then Sm1.length else 0) * S ≤ (if hasBit k1 j.val then a1 else 0) * k := by
      cases hasBit k1 j.val <;> simp [hSm1_le]
    have e2 : (if hasBit k2 j.val then Sm2.length else 0) * S ≤ (if hasBit k2 j.val then a2 else 0) * k := by
      cases hasBit k2 j.val <;> simp [hSm2_le]
    omega
  have hflMask_mono : ∀ uMask : Nat,
      fixedLoadMask 3 k0 k1 k2 Sm0.length Sm1.length Sm2.length uMask * S ≤
      fixedLoadMask 3 k0 k1 k2 a0 a1 a2 uMask * k := by
    intro uMask
    simp only [fixedLoadMask, ← sumFin_mul_right]
    apply sumFin_le
    intro j
    cases hasBit uMask j.val
    · simp
    · exact hflAt_mono j
  let f : Fin 3 → Nat := fun j => fixedLoadAt k0 k1 k2 Sm0.length Sm1.length Sm2.length j.val
  have hf_le : ∀ j : Fin 3, f j ≤ M := by
    intro j
    have h1 : f j * S ≤ fixedLoadAt k0 k1 k2 a0 a1 a2 j.val * k := hflAt_mono j
    have h2 : fixedLoadAt k0 k1 k2 a0 a1 a2 j.val * k ≤ A * k := Nat.mul_le_mul_right k (hf_chk j)
    have h3 : f j * S < M * S := Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hAk_lt_MS
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right h3)
  let cap : Fin 3 → Nat := fun j => M - f j
  have hcap_eq : ∀ uMask : Nat,
      capMask cap uMask + fixedLoadMask 3 k0 k1 k2 Sm0.length Sm1.length Sm2.length uMask =
      countMask 3 uMask * M := by
    intro uMask
    simp only [capMask, fixedLoadMask, countMask, ← sumFin_add, ← sumFin_mul_right]
    apply sumFin_congr
    intro j
    cases hasBit uMask j.val
    · simp
    · simp only [↓reduceIte, Nat.one_mul, cap]
      exact Nat.sub_add_cancel (hf_le j)
  have hhall_step : ∀ (qsum bsum uMask : Nat),
      qsum * S ≤ bsum * k →
      bsum + fixedLoadMask 3 k0 k1 k2 a0 a1 a2 uMask ≤ countMask 3 uMask * A →
      qsum ≤ capMask cap uMask := by
    intro qsum bsum uMask hqb hchk
    have hce := hcap_eq uMask
    have h1 : (qsum + fixedLoadMask 3 k0 k1 k2 Sm0.length Sm1.length Sm2.length uMask) * S ≤
        (bsum + fixedLoadMask 3 k0 k1 k2 a0 a1 a2 uMask) * k := by
      rw [Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add hqb (hflMask_mono uMask)
    have h2 : (bsum + fixedLoadMask 3 k0 k1 k2 a0 a1 a2 uMask) * k ≤
        countMask 3 uMask * (A * k) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right k hchk
    have h3 : (qsum + fixedLoadMask 3 k0 k1 k2 Sm0.length Sm1.length Sm2.length uMask) * S ≤
        (countMask 3 uMask * M) * S := by
      rw [Nat.mul_assoc]
      exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.mul_le_mul_left _ (Nat.le_of_lt hAk_lt_MS))
    have h4 := nat_le_of_mul_le_mul_right h3 hS
    omega
  have hL0 := hhall_step Lg0.length b0 k0 hLg0_le hH0
  have hL1 := hhall_step Lg1.length b1 k1 hLg1_le hH1
  have hL2 := hhall_step Lg2.length b2 k2 hLg2_le hH2
  have hL01 := hhall_step (Lg0.length + Lg1.length) (b0 + b1) (k0 ||| k1)
    (by rw [Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add hLg0_le hLg1_le) hH01
  have hL02 := hhall_step (Lg0.length + Lg2.length) (b0 + b2) (k0 ||| k2)
    (by rw [Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add hLg0_le hLg2_le) hH02
  have hL12 := hhall_step (Lg1.length + Lg2.length) (b1 + b2) (k1 ||| k2)
    (by rw [Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add hLg1_le hLg2_le) hH12
  have hL012 := hhall_step (Lg0.length + Lg1.length + Lg2.length) (b0 + b1 + b2) (k0 ||| k1 ||| k2)
    (by simp only [Nat.add_mul]; exact Nat.add_le_add (Nat.add_le_add hLg0_le hLg1_le) hLg2_le) hH012
  obtain ⟨flow0, flow1, flow2, hf0b, hf1b, hf2b, hf0s, hf1s, hf2s, hfle⟩ :=
    hall_flow_3 Lg0.length Lg1.length Lg2.length k0 k1 k2 cap hL0 hL1 hL2 hL01 hL02 hL12 hL012
  -- Partition Lg0, Lg1, Lg2 across 3 bins
  let caps0 := finList flow0
  let caps1 := finList flow1
  let caps2 := finList flow2
  have hsum_fl : ∀ (fv : Fin 3 → Nat), (finList fv).sum = sumFin fv := fun fv => by
    simp [finList, sumFin]
  have hget_fl : ∀ (fv : Fin 3 → Nat) (j : Fin 3),
      (finList fv)[j.val]'(by rw [finList_length]; exact j.isLt) = fv j := by
    intro fv j
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  let ch0 := chunkList Lg0 caps0
  let ch1 := chunkList Lg1 caps1
  let ch2 := chunkList Lg2 caps2
  have hch0_len : ch0.length = 3 := by simp [ch0, chunkList_length, caps0, finList_length]
  have hch1_len : ch1.length = 3 := by simp [ch1, chunkList_length, caps1, finList_length]
  have hch2_len : ch2.length = 3 := by simp [ch2, chunkList_length, caps2, finList_length]
  have hSm0_nd : Sm0.Nodup := by dsimp only [Sm0]; split; simp; split; exact g.P0_nodup hu; exact hR0nd
  have hSm1_nd : Sm1.Nodup := by dsimp only [Sm1]; split; simp; split; exact g.P1_nodup hu; exact hR1nd
  have hSm2_nd : Sm2.Nodup := by dsimp only [Sm2]; split; simp; split; exact g.P2_nodup hu; exact hR2nd
  have hLg0_nd : Lg0.Nodup := by dsimp only [Lg0]; split; simp; split; exact hR0nd; exact g.P0_nodup hu
  have hLg1_nd : Lg1.Nodup := by dsimp only [Lg1]; split; simp; split; exact hR1nd; exact g.P1_nodup hu
  have hLg2_nd : Lg2.Nodup := by dsimp only [Lg2]; split; simp; split; exact hR2nd; exact g.P2_nodup hu
  let binOf : Fin 3 → List α := fun j =>
    unionAll [
      if hasBit k0 j.val then Sm0 else [],
      if hasBit k1 j.val then Sm1 else [],
      if hasBit k2 j.val then Sm2 else [],
      ch0[j.val]'(by rw [hch0_len]; exact j.isLt),
      ch1[j.val]'(by rw [hch1_len]; exact j.isLt),
      ch2[j.val]'(by rw [hch2_len]; exact j.isLt)
    ]
  have hbin_nd : ∀ j, (binOf j).Nodup := by
    intro j
    apply nodup_unionAll
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · split; exact hSm0_nd; simp
    · split; exact hSm1_nd; simp
    · split; exact hSm2_nd; simp
    · exact chunkList_nodup hLg0_nd caps0 _ (List.getElem_mem _)
    · exact chunkList_nodup hLg1_nd caps1 _ (List.getElem_mem _)
    · exact chunkList_nodup hLg2_nd caps2 _ (List.getElem_mem _)
  have hbin_len : ∀ j : Fin 3, (binOf j).length ≤ M := by
    intro j
    have hle := length_unionAll_le [
      if hasBit k0 j.val then Sm0 else [],
      if hasBit k1 j.val then Sm1 else [],
      if hasBit k2 j.val then Sm2 else [],
      ch0[j.val]'(by rw [hch0_len]; exact j.isLt),
      ch1[j.val]'(by rw [hch1_len]; exact j.isLt),
      ch2[j.val]'(by rw [hch2_len]; exact j.isLt)
    ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hle
    have hc0 : (ch0[j.val]'(by rw [hch0_len]; exact j.isLt)).length ≤ flow0 j := by
      have := chunkList_get_length_le Lg0 caps0 j.val (by simp [caps0, finList_length, j.isLt])
      rwa [hget_fl flow0 j] at this
    have hc1 : (ch1[j.val]'(by rw [hch1_len]; exact j.isLt)).length ≤ flow1 j := by
      have := chunkList_get_length_le Lg1 caps1 j.val (by simp [caps1, finList_length, j.isLt])
      rwa [hget_fl flow1 j] at this
    have hc2 : (ch2[j.val]'(by rw [hch2_len]; exact j.isLt)).length ≤ flow2 j := by
      have := chunkList_get_length_le Lg2 caps2 j.val (by simp [caps2, finList_length, j.isLt])
      rwa [hget_fl flow2 j] at this
    have hs0 : (if hasBit k0 j.val then Sm0 else []).length = if hasBit k0 j.val then Sm0.length else 0 := by
      cases hasBit k0 j.val <;> simp
    have hs1 : (if hasBit k1 j.val then Sm1 else []).length = if hasBit k1 j.val then Sm1.length else 0 := by
      cases hasBit k1 j.val <;> simp
    have hs2 : (if hasBit k2 j.val then Sm2 else []).length = if hasBit k2 j.val then Sm2.length else 0 := by
      cases hasBit k2 j.val <;> simp
    rw [hs0, hs1, hs2] at hle
    have hfl := hfle j
    have hfj := hf_le j
    dsimp only [cap, f, fixedLoadAt] at hfl hfj
    exact Nat.le_trans hle (by omega)
  obtain ⟨E, hEH, hEmiss⟩ := avoid_fin_family havoid binOf hbin_nd hbin_len
  -- Form the 7-tuple (E 0, E 1, E 2, A4, A1, A2, A3)
  let tup : Fin 7 → List α := fun i =>
    match i.val with
    | 0 => E ⟨0, by omega⟩
    | 1 => E ⟨1, by omega⟩
    | 2 => E ⟨2, by omega⟩
    | 3 => A4
    | 4 => g.A1
    | 5 => g.A2
    | _ => g.A3
  have htupH : ∀ i : Fin 7, H (tup i) := by
    intro i
    match i with
    | ⟨0, _⟩ => exact hEH ⟨0, by omega⟩
    | ⟨1, _⟩ => exact hEH ⟨1, by omega⟩
    | ⟨2, _⟩ => exact hEH ⟨2, by omega⟩
    | ⟨3, _⟩ => exact h4
    | ⟨4, _⟩ => exact g.h1
    | ⟨5, _⟩ => exact g.h2
    | ⟨6, _⟩ => exact g.h3
  obtain ⟨u, v, huv⟩ := hprop tup htupH
  have hu1 : u ∈ g.A1 ∨ v ∈ g.A1 := by simpa [tup] using huv ⟨4, by omega⟩
  have hu2 : u ∈ g.A2 ∨ v ∈ g.A2 := by simpa [tup] using huv ⟨5, by omega⟩
  have hu3 : u ∈ g.A3 ∨ v ∈ g.A3 := by simpa [tup] using huv ⟨6, by omega⟩
  have hu4 : u ∈ A4 ∨ v ∈ A4 := by simpa [tup] using huv ⟨3, by omega⟩
  have hEhit : ∀ j : Fin 3, u ∈ E j ∨ v ∈ E j := by
    intro j
    match j with
    | ⟨0, _⟩ => simpa [tup] using huv ⟨0, by omega⟩
    | ⟨1, _⟩ => simpa [tup] using huv ⟨1, by omega⟩
    | ⟨2, _⟩ => simpa [tup] using huv ⟨2, by omega⟩
  have hkill_bin : ∀ (j : Fin 3), u ∈ binOf j → v ∈ binOf j → False := by
    intro j huB hvB
    rcases hEhit j with huE | hvE
    · exact hEmiss j u huB huE
    · exact hEmiss j v hvB hvE
  -- Generic pair killer for (P_i, R_i): if x ∈ P_i and y ∈ R_i, contradiction!
  have hkill_PR0 : ∀ {x y : α}, x ∈ g.P0 → y ∈ R0 → (x = u ∧ y = v ∨ x = v ∧ y = u) → False := by
    intro x y hx hy hxy
    have hr0_ne : r0 ≠ 0 := by
      intro hz; subst hz
      simp only [Nat.zero_mul, Nat.le_zero] at hr0
      have hlen0 : R0.length = 0 := by
        cases hrl : R0.length with
        | zero => rfl
        | succ m =>
          have hpos : (m + 1) * S > 0 := Nat.mul_pos (Nat.zero_lt_succ m) hS
          have hz0 : (m + 1) * S = 0 := by simpa [R0, hrl] using hr0
          omega
      cases hR : R0 with
      | nil => simp [hR] at hy
      | cons _ _ => simp [hR] at hlen0
    have hbe : (r0 == 0) = false := beq_false_of_ne hr0_ne
    have hpair : (x ∈ Sm0 ∧ y ∈ Lg0) ∨ (y ∈ Sm0 ∧ x ∈ Lg0) := by
      dsimp only [Sm0, Lg0]; simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      split
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr ⟨hy, hx⟩
    have hkill_SL : ∀ {a b_ : α}, a ∈ Sm0 → b_ ∈ Lg0 → (a = u ∧ b_ = v ∨ a = v ∧ b_ = u) → False := by
      intro a b_ ha hb hab
      obtain ⟨idx, hidx, hmem⟩ := chunkList_cover caps0 (by rw [hsum_fl, hf0s]; exact Nat.le_refl _) hb
      have hidx3 : idx < 3 := by simpa [caps0, finList_length] using hidx
      let j : Fin 3 := ⟨idx, hidx3⟩
      have hbit : hasBit k0 j.val = true := by
        cases hbk : hasBit k0 j.val
        · have hz0 := hf0b j hbk
          have hlen := chunkList_get_length_le Lg0 caps0 idx hidx
          rw [hget_fl flow0 j, hz0] at hlen
          cases hch : ch0[idx]'(by rw [hch0_len]; exact hidx3) with
          | nil => simp [ch0, hch] at hmem
          | cons _ _ => simp [ch0, hch] at hlen
        · rfl
      have haB : a ∈ binOf j := mem_unionAll.mpr ⟨if hasBit k0 j.val then Sm0 else [], by simp, by simp [hbit, ha]⟩
      have hbB : b_ ∈ binOf j := mem_unionAll.mpr ⟨ch0[j.val]'(by rw [hch0_len]; exact j.isLt), by simp, hmem⟩
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hkill_bin j haB hbB
      · exact hkill_bin j hbB haB
    rcases hpair with ⟨hxS, hyL⟩ | ⟨hyS, hxL⟩
    · exact hkill_SL hxS hyL hxy
    · exact hkill_SL hyS hxL (hxy.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩))
  have hkill_PR1 : ∀ {x y : α}, x ∈ g.P1 → y ∈ R1 → (x = u ∧ y = v ∨ x = v ∧ y = u) → False := by
    intro x y hx hy hxy
    have hr1_ne : r1 ≠ 0 := by
      intro hz; subst hz
      simp only [Nat.zero_mul, Nat.le_zero] at hr1
      have hlen0 : R1.length = 0 := by
        cases hrl : R1.length with
        | zero => rfl
        | succ m =>
          have hpos : (m + 1) * S > 0 := Nat.mul_pos (Nat.zero_lt_succ m) hS
          have hz0 : (m + 1) * S = 0 := by simpa [R1, hrl] using hr1
          omega
      cases hR : R1 with
      | nil => simp [hR] at hy
      | cons _ _ => simp [hR] at hlen0
    have hbe : (r1 == 0) = false := beq_false_of_ne hr1_ne
    have hpair : (x ∈ Sm1 ∧ y ∈ Lg1) ∨ (y ∈ Sm1 ∧ x ∈ Lg1) := by
      dsimp only [Sm1, Lg1]; simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      split
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr ⟨hy, hx⟩
    have hkill_SL : ∀ {a b_ : α}, a ∈ Sm1 → b_ ∈ Lg1 → (a = u ∧ b_ = v ∨ a = v ∧ b_ = u) → False := by
      intro a b_ ha hb hab
      obtain ⟨idx, hidx, hmem⟩ := chunkList_cover caps1 (by rw [hsum_fl, hf1s]; exact Nat.le_refl _) hb
      have hidx3 : idx < 3 := by simpa [caps1, finList_length] using hidx
      let j : Fin 3 := ⟨idx, hidx3⟩
      have hbit : hasBit k1 j.val = true := by
        cases hbk : hasBit k1 j.val
        · have hz0 := hf1b j hbk
          have hlen := chunkList_get_length_le Lg1 caps1 idx hidx
          rw [hget_fl flow1 j, hz0] at hlen
          cases hch : ch1[idx]'(by rw [hch1_len]; exact hidx3) with
          | nil => simp [ch1, hch] at hmem
          | cons _ _ => simp [ch1, hch] at hlen
        · rfl
      have haB : a ∈ binOf j := mem_unionAll.mpr ⟨if hasBit k1 j.val then Sm1 else [], by simp, by simp [hbit, ha]⟩
      have hbB : b_ ∈ binOf j := mem_unionAll.mpr ⟨ch1[j.val]'(by rw [hch1_len]; exact j.isLt), by simp, hmem⟩
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hkill_bin j haB hbB
      · exact hkill_bin j hbB haB
    rcases hpair with ⟨hxS, hyL⟩ | ⟨hyS, hxL⟩
    · exact hkill_SL hxS hyL hxy
    · exact hkill_SL hyS hxL (hxy.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩))
  have hkill_PR2 : ∀ {x y : α}, x ∈ g.P2 → y ∈ R2 → (x = u ∧ y = v ∨ x = v ∧ y = u) → False := by
    intro x y hx hy hxy
    have hr2_ne : r2 ≠ 0 := by
      intro hz; subst hz
      simp only [Nat.zero_mul, Nat.le_zero] at hr2
      have hlen0 : R2.length = 0 := by
        cases hrl : R2.length with
        | zero => rfl
        | succ m =>
          have hpos : (m + 1) * S > 0 := Nat.mul_pos (Nat.zero_lt_succ m) hS
          have hz0 : (m + 1) * S = 0 := by simpa [R2, hrl] using hr2
          omega
      cases hR : R2 with
      | nil => simp [hR] at hy
      | cons _ _ => simp [hR] at hlen0
    have hbe : (r2 == 0) = false := beq_false_of_ne hr2_ne
    have hpair : (x ∈ Sm2 ∧ y ∈ Lg2) ∨ (y ∈ Sm2 ∧ x ∈ Lg2) := by
      dsimp only [Sm2, Lg2]; simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      split
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr ⟨hy, hx⟩
    have hkill_SL : ∀ {a b_ : α}, a ∈ Sm2 → b_ ∈ Lg2 → (a = u ∧ b_ = v ∨ a = v ∧ b_ = u) → False := by
      intro a b_ ha hb hab
      obtain ⟨idx, hidx, hmem⟩ := chunkList_cover caps2 (by rw [hsum_fl, hf2s]; exact Nat.le_refl _) hb
      have hidx3 : idx < 3 := by simpa [caps2, finList_length] using hidx
      let j : Fin 3 := ⟨idx, hidx3⟩
      have hbit : hasBit k2 j.val = true := by
        cases hbk : hasBit k2 j.val
        · have hz0 := hf2b j hbk
          have hlen := chunkList_get_length_le Lg2 caps2 idx hidx
          rw [hget_fl flow2 j, hz0] at hlen
          cases hch : ch2[idx]'(by rw [hch2_len]; exact hidx3) with
          | nil => simp [ch2, hch] at hmem
          | cons _ _ => simp [ch2, hch] at hlen
        · rfl
      have haB : a ∈ binOf j := mem_unionAll.mpr ⟨if hasBit k2 j.val then Sm2 else [], by simp, by simp [hbit, ha]⟩
      have hbB : b_ ∈ binOf j := mem_unionAll.mpr ⟨ch2[j.val]'(by rw [hch2_len]; exact j.isLt), by simp, hmem⟩
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hkill_bin j haB hbB
      · exact hkill_bin j hbB haB
    rcases hpair with ⟨hxS, hyL⟩ | ⟨hyS, hxL⟩
    · exact hkill_SL hxS hyL hxy
    · exact hkill_SL hyS hxL (hxy.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩))
  -- Now classify {u, v} on {A1, A2, A3}, and use u ∈ A4 ∨ v ∈ A4 with A4 disjoint from P0, P1, P2!
  rcases g.classify_2transversal hu1 hu2 hu3 with
    ⟨huP0, hvP1 | hvP2 | hvQ0⟩ | ⟨hvP0, huP1 | huP2 | huQ0⟩ |
    ⟨huP1, hvP2 | hvQ1⟩ | ⟨hvP1, huP2 | huQ1⟩ |
    ⟨huP2, hvQ2⟩ | ⟨hvP2, huQ2⟩
  · rcases hu4 with hu4 | hv4
    · exact hA4_P0 u huP0 hu4
    · exact hA4_P1 v hvP1 hv4
  · rcases hu4 with hu4 | hv4
    · exact hA4_P0 u huP0 hu4
    · exact hA4_P2 v hvP2 hv4
  · rcases hu4 with hu4 | hv4
    · exact hA4_P0 u huP0 hu4
    · exact hkill_PR0 huP0 (mem_interL.mpr ⟨hvQ0, hv4⟩) (Or.inl ⟨rfl, rfl⟩)
  · rcases hu4 with hu4 | hv4
    · exact hA4_P1 u huP1 hu4
    · exact hA4_P0 v hvP0 hv4
  · rcases hu4 with hu4 | hv4
    · exact hA4_P2 u huP2 hu4
    · exact hA4_P0 v hvP0 hv4
  · rcases hu4 with hu4 | hv4
    · exact hkill_PR0 hvP0 (mem_interL.mpr ⟨huQ0, hu4⟩) (Or.inr ⟨rfl, rfl⟩)
    · exact hA4_P0 v hvP0 hv4
  · rcases hu4 with hu4 | hv4
    · exact hA4_P1 u huP1 hu4
    · exact hA4_P2 v hvP2 hv4
  · rcases hu4 with hu4 | hv4
    · exact hA4_P1 u huP1 hu4
    · exact hkill_PR1 huP1 (mem_interL.mpr ⟨hvQ1, hv4⟩) (Or.inl ⟨rfl, rfl⟩)
  · rcases hu4 with hu4 | hv4
    · exact hA4_P2 u huP2 hu4
    · exact hA4_P1 v hvP1 hv4
  · rcases hu4 with hu4 | hv4
    · exact hkill_PR1 hvP1 (mem_interL.mpr ⟨huQ1, hu4⟩) (Or.inr ⟨rfl, rfl⟩)
    · exact hA4_P1 v hvP1 hv4
  · rcases hu4 with hu4 | hv4
    · exact hA4_P2 u huP2 hu4
    · exact hkill_PR2 huP2 (mem_interL.mpr ⟨hvQ2, hv4⟩) (Or.inl ⟨rfl, rfl⟩)
  · rcases hu4 with hu4 | hv4
    · exact hkill_PR2 hvP2 (mem_interL.mpr ⟨huQ2, hu4⟩) (Or.inr ⟨rfl, rfl⟩)
    · exact hA4_P2 v hvP2 hv4

/-! ### 3. 2D Adaptive `RTree` Checker & Adaptive Move 1 Soundness -/

inductive RTree where
  | prune
  | leaf (m0 m1 m2 : Nat)
  | split (axis : Nat) (mid : Nat) (left right : RTree)

def checkRTree (p0 p1 p2 S A : Nat) (runs2 : List Run) :
    RTree → Nat → Nat → Nat → Nat → Bool
  | .prune, r0_lo, _, r1_lo, _ =>
    if r0_lo + r1_lo > S then true
    else (maxInRunsLe runs2 (S - r0_lo - r1_lo)).isNone
  | .leaf m0 m1 m2, r0_lo, r0_hi, r1_lo, r1_hi =>
    if r0_lo + r1_lo > S then true
    else match maxInRunsLe runs2 (S - r0_lo - r1_lo) with
      | none => true
      | some r2_hi => checkHall3Nat p0 p1 p2 r0_hi r1_hi r2_hi m0 m1 m2 A
  | .split axis mid left right, r0_lo, r0_hi, r1_lo, r1_hi =>
    if axis == 0 then
      decide (r0_lo ≤ mid) && decide (mid ≤ r0_hi) &&
      checkRTree p0 p1 p2 S A runs2 left r0_lo mid r1_lo r1_hi &&
      checkRTree p0 p1 p2 S A runs2 right mid r0_hi r1_lo r1_hi
    else
      decide (r1_lo ≤ mid) && decide (mid ≤ r1_hi) &&
      checkRTree p0 p1 p2 S A runs2 left r0_lo r0_hi r1_lo mid &&
      checkRTree p0 p1 p2 S A runs2 right r0_lo r0_hi mid r1_hi

theorem checkRTree_sound {α : Type} [DecidableEq α]
    {H : List α → Prop} {k S A p0 p1 p2 : Nat} {runs2 : List Run}
    (hk : k > 0) (hS : S > 0)
    (hu : IsKUniform H k) (hprop : HasProp2 H 7)
    (havoid : Avoidable H (A * k / S + 1))
    (g : GoodTriple H k)
    {A4 : List α} (h4 : H A4)
    (hA4_P0 : ∀ x, x ∈ g.P0 → x ∉ A4)
    (hA4_P1 : ∀ x, x ∈ g.P1 → x ∉ A4)
    (hA4_P2 : ∀ x, x ∈ g.P2 → x ∉ A4)
    (hp0 : g.P0.length * S ≤ p0 * k)
    (hp1 : g.P1.length * S ≤ p1 * k)
    (hp2 : g.P2.length * S ≤ p2 * k)
    (hsumR : (interL g.Q0 A4).length + (interL g.Q1 A4).length + (interL g.Q2 A4).length ≤ k)
    (hR2_in : InRuns runs2 (interL g.Q2 A4).length k S) :
    ∀ (rt : RTree) (r0_lo r0_hi r1_lo r1_hi : Nat),
      r0_lo * k ≤ (interL g.Q0 A4).length * S →
      (interL g.Q0 A4).length * S ≤ r0_hi * k →
      r1_lo * k ≤ (interL g.Q1 A4).length * S →
      (interL g.Q1 A4).length * S ≤ r1_hi * k →
      checkRTree p0 p1 p2 S A runs2 rt r0_lo r0_hi r1_lo r1_hi = true → False := by
  intro rt
  induction rt with
  | prune =>
    intro r0_lo r0_hi r1_lo r1_hi h0l _ h1l _ hchk
    simp only [checkRTree] at hchk
    have hsum_le : (r0_lo + r1_lo) * k ≤ S * k := by
      have h1 : (r0_lo + r1_lo) * k ≤ ((interL g.Q0 A4).length + (interL g.Q1 A4).length) * S := by
        rw [Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add h0l h1l
      have h2 : ((interL g.Q0 A4).length + (interL g.Q1 A4).length) * S ≤ k * S :=
        Nat.mul_le_mul_right S (by omega)
      rw [Nat.mul_comm S k]
      exact Nat.le_trans h1 h2
    have hnotgt : ¬ (r0_lo + r1_lo > S) := by
      have := nat_le_of_mul_le_mul_right hsum_le hk; omega
    simp only [hnotgt, ↓reduceIte] at hchk
    have hr2le : (interL g.Q2 A4).length * S ≤ (S - r0_lo - r1_lo) * k := by
      have h1 : (interL g.Q0 A4).length * S + (interL g.Q1 A4).length * S +
          (interL g.Q2 A4).length * S ≤ S * k := by
        have h2 := Nat.mul_le_mul_right S hsumR
        simp only [Nat.add_mul] at h2
        rw [Nat.mul_comm S k]; exact h2
      have h3 : (S - r0_lo - r1_lo) * k = S * k - r0_lo * k - r1_lo * k := by
        rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib]
      omega
    obtain ⟨r2_hi, hsome, _⟩ := maxInRunsLe_spec hk hR2_in hr2le
    rw [hsome] at hchk
    simp at hchk
  | leaf m0 m1 m2 =>
    intro r0_lo r0_hi r1_lo r1_hi h0l h0h h1l h1h hchk
    simp only [checkRTree] at hchk
    have hsum_le : (r0_lo + r1_lo) * k ≤ S * k := by
      have h1 : (r0_lo + r1_lo) * k ≤ ((interL g.Q0 A4).length + (interL g.Q1 A4).length) * S := by
        rw [Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add h0l h1l
      have h2 : ((interL g.Q0 A4).length + (interL g.Q1 A4).length) * S ≤ k * S :=
        Nat.mul_le_mul_right S (by omega)
      rw [Nat.mul_comm S k]
      exact Nat.le_trans h1 h2
    have hnotgt : ¬ (r0_lo + r1_lo > S) := by
      have := nat_le_of_mul_le_mul_right hsum_le hk; omega
    simp only [hnotgt, ↓reduceIte] at hchk
    have hr2le : (interL g.Q2 A4).length * S ≤ (S - r0_lo - r1_lo) * k := by
      have h1 : (interL g.Q0 A4).length * S + (interL g.Q1 A4).length * S +
          (interL g.Q2 A4).length * S ≤ S * k := by
        have h2 := Nat.mul_le_mul_right S hsumR
        simp only [Nat.add_mul] at h2
        rw [Nat.mul_comm S k]; exact h2
      have h3 : (S - r0_lo - r1_lo) * k = S * k - r0_lo * k - r1_lo * k := by
        rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib]
      omega
    obtain ⟨r2_hi, hsome, hr2h⟩ := maxInRunsLe_spec hk hR2_in hr2le
    rw [hsome] at hchk
    exact adaptive_3bin_hall_contradiction hS hu hprop havoid g h4 hA4_P0 hA4_P1 hA4_P2
      hp0 hp1 hp2 h0h h1h hr2h hchk
  | split axis mid left right ihl ihr =>
    intro r0_lo r0_hi r1_lo r1_hi h0l h0h h1l h1h hchk
    simp only [checkRTree] at hchk
    split at hchk
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
      by_cases hle : (interL g.Q0 A4).length * S ≤ mid * k
      · exact ihl r0_lo mid r1_lo r1_hi h0l hle h1l h1h hL
      · exact ihr mid r0_hi r1_lo r1_hi (Nat.le_of_lt (Nat.lt_of_not_ge hle)) h0h h1l h1h hR
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
      by_cases hle : (interL g.Q1 A4).length * S ≤ mid * k
      · exact ihl r0_lo r0_hi r1_lo mid h0l h0h h1l hle hL
      · exact ihr r0_lo r0_hi mid r1_hi h0l h0h (Nat.le_of_lt (Nat.lt_of_not_ge hle)) h1h hR

/-- Check an Adaptive Move 1 leaf for a box `[x0, x1] × [b0, b1] × [c0, c1]`. -/
def checkAdaptiveBox (x0 x1 b0 b1 c0 c1 S A : Nat) (runs : List Run)
    (u0 u1 u2 : Nat) (rts : List RTree) : Bool :=
  let s_max := x1 + b1 + c1
  let q0_max := S - (b0 + c0)
  let q1_max := S - (x0 + c0)
  let q2_max := S - (x0 + b0)
  let cr0 := clipRuns runs u0
  let cr1 := clipRuns runs u1
  let cr2 := clipRuns runs u2
  decide (s_max ≤ A) &&
  decide (u0 ≤ q0_max) && decide (u1 ≤ q1_max) && decide (u2 ≤ q2_max) &&
  decide ((q0_max - u0) + (q1_max - u1) + (q2_max - u2) ≤ A - s_max) &&
  if cr0.isEmpty || cr1.isEmpty || cr2.isEmpty then true
  else
    let pairs := cr0.flatMap (fun r0 => cr1.map (fun r1 => (r0, r1)))
    decide (rts.length = pairs.length) &&
    (List.zip pairs rts).all (fun pr =>
      checkRTree x1 b1 c1 S A cr2 pr.2 pr.1.1.1 pr.1.1.2 pr.1.2.1 pr.1.2.2)

private theorem mem_zip_of_mem {β γ : Type} {l1 : List β} {l2 : List γ}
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

/-- Full Adaptive Move 1 Soundness Theorem (valid for ALL `k ≥ 1`, requires only
    `Avoidable H (A * k / S + 3)` and `HasProp2 H 7`). -/
theorem adaptive_move1_contradiction {α : Type} [DecidableEq α]
    {H : List α → Prop} {k S A x0 x1 b0 b1 c0 c1 u0 u1 u2 : Nat}
    {runs : List Run} {rts : List RTree}
    (hk : k > 0) (hS : S > 0)
    (hu : IsKUniform H k) (hprop : HasProp2 H 7)
    (havoid : Avoidable H (A * k / S + 3))
    (halive : ∀ E F, H E → H F → InRuns runs (interL E F).length k S)
    (g : GoodTriple H k)
    (hx0 : x0 * k ≤ g.P0.length * S) (hx1 : g.P0.length * S ≤ x1 * k)
    (hb0 : b0 * k ≤ g.P1.length * S) (hb1 : g.P1.length * S ≤ b1 * k)
    (hc0 : c0 * k ≤ g.P2.length * S) (hc1 : g.P2.length * S ≤ c1 * k)
    (hcheck : checkAdaptiveBox x0 x1 b0 b1 c0 c1 S A runs u0 u1 u2 rts = true) : False := by
  simp only [checkAdaptiveBox, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨hs_le, hu0_le⟩, hu1_le⟩, hu2_le⟩, hslack⟩, htail⟩
  -- Build B1 = P0 ∪ P1 ∪ P2 ∪ D0 ∪ D1 ∪ D2 where |D_t| = |Q_t| - (u_t * k / S)
  let d0 := g.Q0.length - u0 * k / S
  let d1 := g.Q1.length - u1 * k / S
  let d2 := g.Q2.length - u2 * k / S
  obtain ⟨D0, hD0nd, hD0len, hD0sub⟩ :=
    exists_subset_of_length (n := d0) (g.Q0_nodup hu) (Nat.sub_le g.Q0.length _)
  obtain ⟨D1, hD1nd, hD1len, hD1sub⟩ :=
    exists_subset_of_length (n := d1) (g.Q1_nodup hu) (Nat.sub_le g.Q1.length _)
  obtain ⟨D2, hD2nd, hD2len, hD2sub⟩ :=
    exists_subset_of_length (n := d2) (g.Q2_nodup hu) (Nat.sub_le g.Q2.length _)
  let B1 := unionAll [g.P0, g.P1, g.P2, D0, D1, D2]
  have hB1nd : B1.Nodup := by
    apply nodup_unionAll
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact g.P0_nodup hu
    · exact g.P1_nodup hu
    · exact g.P2_nodup hu
    · exact hD0nd
    · exact hD1nd
    · exact hD2nd
  -- Bound d_t * S < (q_max_t - u_t) * k + S
  have hQ0_le : g.Q0.length * S ≤ (S - (b0 + c0)) * k := by
    have hq := g.len_P1_add_P2_add_Q0 hu
    have h1 : g.Q0.length * S + g.P1.length * S + g.P2.length * S = k * S := by
      have ha : g.Q0.length + g.P1.length + g.P2.length = k := by omega
      rw [← Nat.add_mul, ← Nat.add_mul, ha]
    by_cases hbc : b0 + c0 ≤ S
    · have h2 : (S - (b0 + c0)) * k = k * S - (b0 * k + c0 * k) := by
        rw [Nat.mul_sub_right_distrib, Nat.add_mul, Nat.mul_comm S k]
      omega
    · have h2 : S * k < (b0 + c0) * k := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge hbc) hk
      have h3 : (b0 + c0) * k ≤ (g.P1.length + g.P2.length) * S := by
        rw [Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add hb0 hc0
      have h4 : (g.P1.length + g.P2.length) * S ≤ k * S := Nat.mul_le_mul_right S (by omega)
      rw [Nat.mul_comm S k] at h2
      omega
  have hQ1_le : g.Q1.length * S ≤ (S - (x0 + c0)) * k := by
    have hq := g.len_P0_add_P2_add_Q1 hu
    have h1 : g.Q1.length * S + g.P0.length * S + g.P2.length * S = k * S := by
      have ha : g.Q1.length + g.P0.length + g.P2.length = k := by omega
      rw [← Nat.add_mul, ← Nat.add_mul, ha]
    by_cases hxc : x0 + c0 ≤ S
    · have h2 : (S - (x0 + c0)) * k = k * S - (x0 * k + c0 * k) := by
        rw [Nat.mul_sub_right_distrib, Nat.add_mul, Nat.mul_comm S k]
      omega
    · have h2 : S * k < (x0 + c0) * k := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge hxc) hk
      have h3 : (x0 + c0) * k ≤ (g.P0.length + g.P2.length) * S := by
        rw [Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add hx0 hc0
      have h4 : (g.P0.length + g.P2.length) * S ≤ k * S := Nat.mul_le_mul_right S (by omega)
      rw [Nat.mul_comm S k] at h2
      omega
  have hQ2_le : g.Q2.length * S ≤ (S - (x0 + b0)) * k := by
    have hq := g.len_P0_add_P1_add_Q2 hu
    have h1 : g.Q2.length * S + g.P0.length * S + g.P1.length * S = k * S := by
      have ha : g.Q2.length + g.P0.length + g.P1.length = k := by omega
      rw [← Nat.add_mul, ← Nat.add_mul, ha]
    by_cases hxb : x0 + b0 ≤ S
    · have h2 : (S - (x0 + b0)) * k = k * S - (x0 * k + b0 * k) := by
        rw [Nat.mul_sub_right_distrib, Nat.add_mul, Nat.mul_comm S k]
      omega
    · have h2 : S * k < (x0 + b0) * k := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge hxb) hk
      have h3 : (x0 + b0) * k ≤ (g.P0.length + g.P1.length) * S := by
        rw [Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add hx0 hb0
      have h4 : (g.P0.length + g.P1.length) * S ≤ k * S := Nat.mul_le_mul_right S (by omega)
      rw [Nat.mul_comm S k] at h2
      omega
  have hd_bound : ∀ (qL qM u : Nat), qL * S ≤ qM * k → u ≤ qM →
      (qL - u * k / S) * S < (qM - u) * k + S := by
    intro qL qM u hqM huM
    by_cases h : u * k / S ≤ qL
    · have h1 : (qL - u * k / S) * S = qL * S - (u * k / S) * S := Nat.mul_sub_right_distrib _ _ _
      have h2 := Nat.div_add_mod (u * k) S
      have h3 := Nat.mod_lt (u * k) hS
      have h4 : (qM - u) * k = qM * k - u * k := Nat.mul_sub_right_distrib _ _ _
      have h5 : u * k ≤ qM * k := Nat.mul_le_mul_right k huM
      have h6 : (u * k / S) * S + (u * k) % S = u * k := by rw [Nat.mul_comm]; exact h2
      omega
    · have hz : qL - u * k / S = 0 := by omega
      rw [hz, Nat.zero_mul]
      omega
  have hd0_lt := hd_bound g.Q0.length (S - (b0 + c0)) u0 hQ0_le hu0_le
  have hd1_lt := hd_bound g.Q1.length (S - (x0 + c0)) u1 hQ1_le hu1_le
  have hd2_lt := hd_bound g.Q2.length (S - (x0 + b0)) u2 hQ2_le hu2_le
  have hB1len : B1.length ≤ A * k / S + 3 := by
    have h1 := length_unionAll_le [g.P0, g.P1, g.P2, D0, D1, D2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h1
    have htot : (g.P0.length + g.P1.length + g.P2.length + d0 + d1 + d2) * S <
        (A * k / S + 4) * S := by
      have hl : (g.P0.length + g.P1.length + g.P2.length + d0 + d1 + d2) * S =
          g.P0.length * S + g.P1.length * S + g.P2.length * S + d0 * S + d1 * S + d2 * S := by
        simp only [Nat.add_mul]
      have hAk : A * k < (A * k / S + 1) * S := by
        have hd := Nat.div_add_mod (A * k) S
        have hm := Nat.mod_lt (A * k) hS
        have hsm : (A * k / S + 1) * S = S * (A * k / S) + S := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      have hr : (A * k / S + 4) * S = (A * k / S + 1) * S + 3 * S := by rw [← Nat.add_mul]
      have hsum_k : (x1 + b1 + c1 + ((S - (b0 + c0) - u0) + (S - (x0 + c0) - u1) +
          (S - (x0 + b0) - u2))) * k ≤ A * k :=
        Nat.mul_le_mul_right k (by omega)
      simp only [Nat.add_mul] at hsum_k
      dsimp only [d0, d1, d2] at hl ⊢
      omega
    have hlt4 := Nat.lt_of_mul_lt_mul_right htot
    have hB1_le : B1.length ≤ g.P0.length + g.P1.length + g.P2.length + d0 + d1 + d2 := by
      dsimp only [B1]
      omega
    omega
  -- Pick A4 avoiding B1!
  obtain ⟨A4, h4, hA4miss⟩ := havoid B1 hB1nd hB1len
  have hA4_P0 : ∀ x, x ∈ g.P0 → x ∉ A4 := fun x hx =>
    hA4miss x (mem_unionAll.mpr ⟨g.P0, by simp, hx⟩)
  have hA4_P1 : ∀ x, x ∈ g.P1 → x ∉ A4 := fun x hx =>
    hA4miss x (mem_unionAll.mpr ⟨g.P1, by simp, hx⟩)
  have hA4_P2 : ∀ x, x ∈ g.P2 → x ∉ A4 := fun x hx =>
    hA4miss x (mem_unionAll.mpr ⟨g.P2, by simp, hx⟩)
  -- Key identities: interL g.Q0 A4 has same length as interL g.A3 A4, etc.!
  have hlenR0_eq : (interL g.Q0 A4).length = (interL g.A3 A4).length := by
    apply length_eq_of_nodup_iff (nodup_interL (g.Q0_nodup hu)) (nodup_interL (hu g.A3 g.h3).1)
    intro x
    simp only [mem_interL, GoodTriple.Q0, mem_diffL, mem_unionL]
    constructor
    · rintro ⟨⟨hx3, _⟩, hx4⟩; exact ⟨hx3, hx4⟩
    · rintro ⟨hx3, hx4⟩
      refine ⟨⟨hx3, ?_⟩, hx4⟩
      rintro (hx1 | hx2)
      · exact hA4_P1 x (mem_interL.mpr ⟨hx1, hx3⟩) hx4
      · exact hA4_P2 x (mem_interL.mpr ⟨hx2, hx3⟩) hx4
  have hlenR1_eq : (interL g.Q1 A4).length = (interL g.A2 A4).length := by
    apply length_eq_of_nodup_iff (nodup_interL (g.Q1_nodup hu)) (nodup_interL (hu g.A2 g.h2).1)
    intro x
    simp only [mem_interL, GoodTriple.Q1, mem_diffL, mem_unionL]
    constructor
    · rintro ⟨⟨hx2, _⟩, hx4⟩; exact ⟨hx2, hx4⟩
    · rintro ⟨hx2, hx4⟩
      refine ⟨⟨hx2, ?_⟩, hx4⟩
      rintro (hx1 | hx3)
      · exact hA4_P0 x (mem_interL.mpr ⟨hx1, hx2⟩) hx4
      · exact hA4_P2 x (mem_interL.mpr ⟨hx2, hx3⟩) hx4
  have hlenR2_eq : (interL g.Q2 A4).length = (interL g.A1 A4).length := by
    apply length_eq_of_nodup_iff (nodup_interL (g.Q2_nodup hu)) (nodup_interL (hu g.A1 g.h1).1)
    intro x
    simp only [mem_interL, GoodTriple.Q2, mem_diffL, mem_unionL]
    constructor
    · rintro ⟨⟨hx1, _⟩, hx4⟩; exact ⟨hx1, hx4⟩
    · rintro ⟨hx1, hx4⟩
      refine ⟨⟨hx1, ?_⟩, hx4⟩
      rintro (hx2 | hx3)
      · exact hA4_P0 x (mem_interL.mpr ⟨hx1, hx2⟩) hx4
      · exact hA4_P1 x (mem_interL.mpr ⟨hx1, hx3⟩) hx4
  -- Upper bounds |R_t| * S ≤ u_t * k
  have hR_cap : ∀ (Q D : List α) (u : Nat), Q.Nodup → D.Nodup →
      D.length = Q.length - u * k / S → (∀ x, x ∈ D → x ∈ Q) →
      (∀ x, x ∈ D → x ∉ A4) → (interL Q A4).length * S ≤ u * k := by
    intro Q D u hQnd hDnd hDlen hDsub hDmiss
    have hsub : ∀ x, x ∈ interL Q A4 → x ∈ diffL Q D := by
      intro x hx
      have ⟨hxQ, hx4⟩ := mem_interL.mp hx
      exact mem_diffL.mpr ⟨hxQ, fun hxD => hDmiss x hxD hx4⟩
    have hle := length_sublist_le_of_nodup (nodup_interL hQnd) hsub
    have hdu := length_interL_add_diffL Q D
    have hiD : (interL Q D).length = D.length := by
      apply length_eq_of_nodup_iff (nodup_interL hQnd) hDnd
      intro x; simp only [mem_interL]; exact ⟨And.right, fun hx => ⟨hDsub x hx, hx⟩⟩
    have hRle : (interL Q A4).length ≤ u * k / S := by omega
    have hmul : (interL Q A4).length * S ≤ (u * k / S) * S := Nat.mul_le_mul_right S hRle
    have hdiv := Nat.div_add_mod (u * k) S
    rw [Nat.mul_comm] at hdiv
    omega
  have hR0_le : (interL g.Q0 A4).length * S ≤ u0 * k :=
    hR_cap g.Q0 D0 u0 (g.Q0_nodup hu) hD0nd hD0len hD0sub
      (fun x hx => hA4miss x (mem_unionAll.mpr ⟨D0, by simp, hx⟩))
  have hR1_le : (interL g.Q1 A4).length * S ≤ u1 * k :=
    hR_cap g.Q1 D1 u1 (g.Q1_nodup hu) hD1nd hD1len hD1sub
      (fun x hx => hA4miss x (mem_unionAll.mpr ⟨D1, by simp, hx⟩))
  have hR2_le : (interL g.Q2 A4).length * S ≤ u2 * k :=
    hR_cap g.Q2 D2 u2 (g.Q2_nodup hu) hD2nd hD2len hD2sub
      (fun x hx => hA4miss x (mem_unionAll.mpr ⟨D2, by simp, hx⟩))
  -- Disjointness of R0, R1, R2 inside A4 => |R0| + |R1| + |R2| ≤ k
  have hsumR : (interL g.Q0 A4).length + (interL g.Q1 A4).length + (interL g.Q2 A4).length ≤ k := by
    have h01 : ∀ x, x ∈ interL g.Q0 A4 → x ∉ interL g.Q1 A4 := by
      intro x h0 h1
      have hq0 := (mem_interL.mp h0).1; have hq1 := (mem_interL.mp h1).1
      rw [GoodTriple.Q0, mem_diffL, mem_unionL] at hq0
      rw [GoodTriple.Q1, mem_diffL] at hq1
      exact hq0.2 (Or.inr hq1.1)
    have h01_2 : ∀ x, x ∈ interL g.Q0 A4 ++ interL g.Q1 A4 → x ∉ interL g.Q2 A4 := by
      intro x h01m h2
      have hq2 := (mem_interL.mp h2).1
      rw [GoodTriple.Q2, mem_diffL, mem_unionL] at hq2
      rw [List.mem_append] at h01m
      rcases h01m with h0 | h1
      · exact hq2.2 (Or.inr (mem_diffL.mp (mem_interL.mp h0).1).1)
      · exact hq2.2 (Or.inl (mem_diffL.mp (mem_interL.mp h1).1).1)
    have hnd := nodup_append_of_disjoint
      (nodup_append_of_disjoint (nodup_interL (g.Q0_nodup hu)) (nodup_interL (g.Q1_nodup hu)) h01)
      (nodup_interL (g.Q2_nodup hu)) h01_2
    have hsub : ∀ x, x ∈ (interL g.Q0 A4 ++ interL g.Q1 A4) ++ interL g.Q2 A4 → x ∈ A4 := by
      intro x hx
      simp only [List.mem_append] at hx
      rcases hx with (h | h) | h <;> exact (mem_interL.mp h).2
    have hle := length_sublist_le_of_nodup hnd hsub
    simp only [List.length_append, (hu A4 h4).2] at hle
    exact hle
  -- Each |R_t| lies in clipRuns runs u_t!
  have hR0_cr : InRuns (clipRuns runs u0) (interL g.Q0 A4).length k S :=
    inRuns_clipRuns hk (by rw [hlenR0_eq]; exact halive g.A3 A4 g.h3 h4) hR0_le
  have hR1_cr : InRuns (clipRuns runs u1) (interL g.Q1 A4).length k S :=
    inRuns_clipRuns hk (by rw [hlenR1_eq]; exact halive g.A2 A4 g.h2 h4) hR1_le
  have hR2_cr : InRuns (clipRuns runs u2) (interL g.Q2 A4).length k S :=
    inRuns_clipRuns hk (by rw [hlenR2_eq]; exact halive g.A1 A4 g.h1 h4) hR2_le
  -- Now finish via htail!
  by_cases hemp : (clipRuns runs u0).isEmpty || (clipRuns runs u1).isEmpty || (clipRuns runs u2).isEmpty
  · simp only [Bool.or_eq_true, List.isEmpty_iff] at hemp
    rcases hemp with (he | he) | he
    · obtain ⟨r, hr, _⟩ := hR0_cr; rw [he] at hr; simp at hr
    · obtain ⟨r, hr, _⟩ := hR1_cr; rw [he] at hr; simp at hr
    · obtain ⟨r, hr, _⟩ := hR2_cr; rw [he] at hr; simp at hr
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at htail
    rcases htail with ⟨hrts_len, hall_rt⟩
    obtain ⟨r0, hr0_mem, hr0_lo, hr0_hi⟩ := hR0_cr
    obtain ⟨r1, hr1_mem, hr1_lo, hr1_hi⟩ := hR1_cr
    have hpair_mem : (r0, r1) ∈ (clipRuns runs u0).flatMap (fun a => (clipRuns runs u1).map (fun b => (a, b))) := by
      rw [List.mem_flatMap]
      exact ⟨r0, hr0_mem, List.mem_map.mpr ⟨r1, hr1_mem, rfl⟩⟩
    obtain ⟨rt, hzip⟩ := mem_zip_of_mem hrts_len hpair_mem
    have hrt_chk := hall_rt ((r0, r1), rt) hzip
    exact checkRTree_sound hk hS hu hprop (avoid_of_le havoid (by omega)) g h4
      hA4_P0 hA4_P1 hA4_P2 hx1 hb1 hc1 hsumR hR2_cr rt r0.1 r0.2 r1.1 r1.2 hr0_lo hr0_hi hr1_lo hr1_hi hrt_chk

/-! ### 4. Direct Closure (for `r = 8`) & Complete Case 4a + 4b Closure (for `r = 7`) -/

/-- Direct Closure Lemma: if every pair of edges intersects in at least `y_min * k / S` elements
    (with `0 < y_min ≤ S`) and `k - divCeil (y_min * k) S + 1 ≤ bound`, then `Avoidable H bound` is impossible. -/
theorem direct_closure_contradiction {α : Type} [DecidableEq α]
    {H : List α → Prop} {k S y_min bound : Nat}
    (hk : k ≥ 1) (hS : S > 0) (hy_pos : y_min > 0) (hyS : y_min ≤ S)
    (hu : IsKUniform H k) (havoid : Avoidable H bound)
    (hgap : ∀ E F, H E → H F → y_min * k ≤ (interL E F).length * S)
    (hfit : k - divCeil (y_min * k) S + 1 ≤ bound) : False := by
  obtain ⟨A1, h1, _⟩ := havoid [] (by simp) (Nat.zero_le _)
  let req := divCeil (y_min * k) S
  have hreq_le : req ≤ k := by
    apply divCeil_le_of_le_mul hS
    rw [Nat.mul_comm k S]
    exact Nat.mul_le_mul_right k hyS
  have hreq_pos : req ≥ 1 := by
    have hpos : y_min * k > 0 := Nat.mul_pos hy_pos hk
    have hle := le_divCeil_mul (a := y_min * k) hS
    cases h : divCeil (y_min * k) S with
    | zero => rw [h, Nat.zero_mul] at hle; omega
    | succ _ => omega
  let tLen := k - req + 1
  have htLen_k : tLen ≤ k := by omega
  obtain ⟨T, hTnd, hTlen, hTsub⟩ :=
    exists_subset_of_length (hu A1 h1).1 (by rw [(hu A1 h1).2]; exact htLen_k)
  obtain ⟨E, hE, hEmiss⟩ := havoid T hTnd (by omega)
  have hIE : req ≤ (interL A1 E).length := by
    apply divCeil_le_of_le_mul hS
    exact hgap A1 E h1 hE
  have hsub : ∀ x, x ∈ interL A1 E → x ∈ diffL A1 T := by
    intro x hx
    have ⟨hx1, hxE⟩ := mem_interL.mp hx
    exact mem_diffL.mpr ⟨hx1, fun hxT => hEmiss x hxT hxE⟩
  have hle := length_sublist_le_of_nodup (nodup_interL (hu A1 h1).1) hsub
  have hdu := length_interL_add_diffL A1 T
  have hiT : (interL A1 T).length = tLen := by
    rw [← hTlen]
    apply length_eq_of_nodup_iff (nodup_interL (hu A1 h1).1) hTnd
    intro x; simp only [mem_interL]; exact ⟨And.right, fun h => ⟨hTsub x h, h⟩⟩
  have hA1len := (hu A1 h1).2
  omega

/-- Finite integer maximization over `{0, ..., bound}`: if some pair has intersection `≤ bound`,
    there exists a pair maximizing its intersection size among all pairs with intersection `≤ bound`. -/
private theorem exists_max_small_pair {α : Type} [DecidableEq α] {H : List α → Prop} (B : Nat)
    (hex : ∃ A1 A3, H A1 ∧ H A3 ∧ (interL A1 A3).length ≤ B) :
    ∃ A1 A3, H A1 ∧ H A3 ∧ (interL A1 A3).length ≤ B ∧
      ∀ E F, H E → H F → (interL E F).length ≤ B →
        (interL E F).length ≤ (interL A1 A3).length := by
  -- Strong induction from B down to 0
  have haux : ∀ n : Nat, (∃ A1 A3, H A1 ∧ H A3 ∧ (interL A1 A3).length ≤ n) →
      ∃ A1 A3, H A1 ∧ H A3 ∧ (interL A1 A3).length ≤ n ∧
        ∀ E F, H E → H F → (interL E F).length ≤ n →
          (interL E F).length ≤ (interL A1 A3).length := by
    intro n
    induction n with
    | zero =>
      rintro ⟨A1, A3, h1, h3, h0⟩
      exact ⟨A1, A3, h1, h3, h0, fun E F _ _ hEF => by omega⟩
    | succ m ih =>
      intro h
      by_cases htop : ∃ A1 A3, H A1 ∧ H A3 ∧ (interL A1 A3).length = m + 1
      · obtain ⟨A1, A3, h1, h3, heq⟩ := htop
        exact ⟨A1, A3, h1, h3, by omega, fun E F _ _ hEF => by omega⟩
      · have hle : ∃ A1 A3, H A1 ∧ H A3 ∧ (interL A1 A3).length ≤ m := by
          obtain ⟨A1, A3, h1, h3, hlm⟩ := h
          have hne : (interL A1 A3).length ≠ m + 1 := fun eq => htop ⟨A1, A3, h1, h3, eq⟩
          exact ⟨A1, A3, h1, h3, by omega⟩
        obtain ⟨A1, A3, h1, h3, hlm, hmax⟩ := ih hle
        refine ⟨A1, A3, h1, h3, by omega, fun E F hE hF hEF => ?_⟩
        have hne : (interL E F).length ≠ m + 1 := fun eq => htop ⟨E, F, hE, hF, eq⟩
        exact hmax E F hE hF (by omega)
  exact haux B hex

/-- Complete Case 4 Closure Theorem (BOTH Subcases 4a and 4b) for Theorem 1:
    `α = 173/200`, `x_max = 7/80`, `y_min = 21/40`, valid unconditionally for ALL `k ≥ 1`. -/
theorem case4_r7_contradiction {α : Type} [DecidableEq α]
    {H : List α → Prop} {k : Nat}
    (hk : k ≥ 1) (hu : IsKUniform H k) (hprop : HasProp2 H 7)
    (havoid : Avoidable H (173 * k / 200 + 10))
    (hgap : ∀ E F, H E → H F → (interL E F).length * 80 ≤ 7 * k ∨ 21 * k ≤ (interL E F).length * 40) :
    False := by
  let Xmax := 7 * k / 80
  have hgap' : ∀ E F, H E → H F → (interL E F).length ≤ Xmax ∨ 21 * k ≤ (interL E F).length * 40 := by
    intro E F hE hF
    rcases hgap E F hE hF with h1 | h2
    · exact Or.inl ((Nat.le_div_iff_mul_le (by omega)).mpr h1)
    · exact Or.inr h2
  -- Step 1: Must exist a small-intersection pair (else direct closure with y_min = 21/40!)
  have hex_small : ∃ A1 A3, H A1 ∧ H A3 ∧ (interL A1 A3).length ≤ Xmax := by
    apply Classical.byContradiction
    intro hno
    have hall_big : ∀ E F, H E → H F → 21 * k ≤ (interL E F).length * 40 := by
      intro E F hE hF
      rcases hgap' E F hE hF with hs | hb
      · exact False.elim (hno ⟨E, F, hE, hF, hs⟩)
      · exact hb
    have hfit : k - divCeil (21 * k) 40 + 1 ≤ 173 * k / 200 + 10 := by
      have hge := le_divCeil_mul (a := 21 * k) (b := 40) (by omega)
      omega
    exact direct_closure_contradiction (S := 40) (y_min := 21) hk (by omega) (by omega) (by omega)
      hu havoid hall_big hfit
  -- Step 2: Pick (A1, A3) maximizing X = |A1 ∩ A3| ≤ Xmax
  obtain ⟨A1, A3, h1, h3, hXle, hXmax⟩ := exists_max_small_pair Xmax hex_small
  let X := (interL A1 A3).length
  have hX80 : X * 80 ≤ 7 * k := by
    have h1 := Nat.mul_le_mul_right 80 hXle
    have h2 := Nat.div_add_mod (7 * k) 80
    rw [Nat.mul_comm] at h2
    omega
  -- Step 3: Apply polytope_good_triple to (A1, A3) with gamma = 1/2, S = 200, A = 173!
  have hX200 : X * 200 ≤ 173 * k := by omega
  obtain ⟨g, hg1, hg2, hb_ineq, hc_ineq, _⟩ :=
    polytope_good_triple (S := 200) (A := 173) (gn := 1) (gd := 2)
      (by omega) (by omega) (by omega) hu (avoid_of_le havoid (by omega)) h1 h3 hX200
  -- Note g.A1 = A1, g.A2 = A3, g.A3 = A2 (avoiding B1 ∪ B3)!
  -- Both |g.P1| = |A1 ∩ A2| and |g.P2| = |A3 ∩ A2| satisfy 200*P + 100*X ≤ (200 - 173/2)*k, i.e., 400*P ≤ 227*k - 200*X!
  have hP1_ub : 400 * g.P1.length ≤ 227 * k - 200 * X := by
    have hP0eq : g.P0.length = X := by simp [GoodTriple.P0, hg1, hg2, X]
    rw [hP0eq] at hb_ineq
    omega
  have hP2_ub : 400 * g.P2.length ≤ 227 * k - 200 * X := by
    have hP0eq : g.P0.length = X := by simp [GoodTriple.P0, hg1, hg2, X]
    rw [hP0eq] at hc_ineq
    omega
  have hP12_sum : g.P1.length + g.P2.length ≤ k := by
    have := g.len_P1_add_P2_add_Q0 hu; omega
  -- Helper: either BOTH |g.P1|, |g.P2| ≤ Xmax (Subcase 4a) OR exactly one is ≥ 21k/40 and the other ≤ X (Subcase 4b)!
  -- Subcase 4a handler (completely symmetric in P0, P1, P2 all ≤ Xmax):
  have hsub4a : g.P1.length ≤ Xmax → g.P2.length ≤ Xmax → False := by
    intro h1s h2s
    let B1' := unionAll [g.P0, g.P1, g.P2]
    have hB1'nd : B1'.Nodup := by
      apply nodup_unionAll; intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact g.P0_nodup hu
      · exact g.P1_nodup hu
      · exact g.P2_nodup hu
    have hB1'len : B1'.length ≤ 173 * k / 200 + 10 := by
      have h1u := length_unionAll_le [g.P0, g.P1, g.P2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h1u
      have hP0eq : g.P0.length = X := by simp [GoodTriple.P0, hg1, hg2, X]
      have hB : B1'.length ≤ g.P0.length + g.P1.length + g.P2.length := by dsimp only [B1']; omega
      dsimp only [Xmax] at h1s h2s hXle
      omega
    obtain ⟨A4, h4, hA4miss⟩ := havoid B1' hB1'nd hB1'len
    have hA4_P0 : ∀ x, x ∈ g.P0 → x ∉ A4 := fun x hx => hA4miss x (mem_unionAll.mpr ⟨g.P0, by simp, hx⟩)
    have hA4_P1 : ∀ x, x ∈ g.P1 → x ∉ A4 := fun x hx => hA4miss x (mem_unionAll.mpr ⟨g.P1, by simp, hx⟩)
    have hA4_P2 : ∀ x, x ∈ g.P2 → x ∉ A4 := fun x hx => hA4miss x (mem_unionAll.mpr ⟨g.P2, by simp, hx⟩)
    -- Compute |R0| = |A4 ∩ g.A3|, |R1| = |A4 ∩ g.A2|, |R2| = |A4 ∩ g.A1|
    have hlenR0 : (interL g.Q0 A4).length = (interL g.A3 A4).length := by
      apply length_eq_of_nodup_iff (nodup_interL (g.Q0_nodup hu)) (nodup_interL (hu g.A3 g.h3).1)
      intro x; simp only [mem_interL, GoodTriple.Q0, mem_diffL, mem_unionL]
      exact ⟨fun ⟨⟨h, _⟩, h4x⟩ => ⟨h, h4x⟩, fun ⟨h, h4x⟩ => ⟨⟨h, fun o => o.elim
        (fun hx1 => hA4_P1 x (mem_interL.mpr ⟨hx1, h⟩) h4x)
        (fun hx2 => hA4_P2 x (mem_interL.mpr ⟨hx2, h⟩) h4x)⟩, h4x⟩⟩
    have hlenR1 : (interL g.Q1 A4).length = (interL g.A2 A4).length := by
      apply length_eq_of_nodup_iff (nodup_interL (g.Q1_nodup hu)) (nodup_interL (hu g.A2 g.h2).1)
      intro x; simp only [mem_interL, GoodTriple.Q1, mem_diffL, mem_unionL]
      exact ⟨fun ⟨⟨h, _⟩, h4x⟩ => ⟨h, h4x⟩, fun ⟨h, h4x⟩ => ⟨⟨h, fun o => o.elim
        (fun hx1 => hA4_P0 x (mem_interL.mpr ⟨hx1, h⟩) h4x)
        (fun hx3 => hA4_P2 x (mem_interL.mpr ⟨h, hx3⟩) h4x)⟩, h4x⟩⟩
    have hlenR2 : (interL g.Q2 A4).length = (interL g.A1 A4).length := by
      apply length_eq_of_nodup_iff (nodup_interL (g.Q2_nodup hu)) (nodup_interL (hu g.A1 g.h1).1)
      intro x; simp only [mem_interL, GoodTriple.Q2, mem_diffL, mem_unionL]
      exact ⟨fun ⟨⟨h, _⟩, h4x⟩ => ⟨h, h4x⟩, fun ⟨h, h4x⟩ => ⟨⟨h, fun o => o.elim
        (fun hx2 => hA4_P0 x (mem_interL.mpr ⟨h, hx2⟩) h4x)
        (fun hx3 => hA4_P1 x (mem_interL.mpr ⟨h, hx3⟩) h4x)⟩, h4x⟩⟩
    -- |R0| + |R1| + |R2| ≤ k
    have hsumR : (interL g.Q0 A4).length + (interL g.Q1 A4).length + (interL g.Q2 A4).length ≤ k := by
      have h01 : ∀ x, x ∈ interL g.Q0 A4 → x ∉ interL g.Q1 A4 := fun x h0 h1 =>
        (mem_diffL.mp (mem_interL.mp h0).1).2 (mem_unionL.mpr (Or.inr (mem_diffL.mp (mem_interL.mp h1).1).1))
      have h01_2 : ∀ x, x ∈ interL g.Q0 A4 ++ interL g.Q1 A4 → x ∉ interL g.Q2 A4 := by
        intro x hm h2
        rw [List.mem_append] at hm
        rcases hm with h0 | h1
        · exact (mem_diffL.mp (mem_interL.mp h2).1).2 (mem_unionL.mpr (Or.inr (mem_diffL.mp (mem_interL.mp h0).1).1))
        · exact (mem_diffL.mp (mem_interL.mp h2).1).2 (mem_unionL.mpr (Or.inl (mem_diffL.mp (mem_interL.mp h1).1).1))
      have hnd := nodup_append_of_disjoint
        (nodup_append_of_disjoint (nodup_interL (g.Q0_nodup hu)) (nodup_interL (g.Q1_nodup hu)) h01)
        (nodup_interL (g.Q2_nodup hu)) h01_2
      have hle := length_sublist_le_of_nodup hnd (fun x hx => by
        simp only [List.mem_append] at hx
        rcases hx with (h | h) | h <;> exact (mem_interL.mp h).2)
      simp only [List.length_append, (hu A4 h4).2] at hle; exact hle
    -- Since 2 * 21/40 > 1, at most ONE of R0, R1, R2 exceeds Xmax!
    -- Apply adaptive_3bin_hall_contradiction directly with S = 80, A = 69 (< 173/200 = 69.2/80)!
    have hP0_80 : g.P0.length * 80 ≤ 7 * k := by simp [GoodTriple.P0, hg1, hg2, X]; exact hX80
    have hP1_80 : g.P1.length * 80 ≤ 7 * k := by
      have h1 := Nat.mul_le_mul_right 80 h1s
      have h2 := Nat.div_add_mod (7 * k) 80; rw [Nat.mul_comm] at h2; omega
    have hP2_80 : g.P2.length * 80 ≤ 7 * k := by
      have h1 := Nat.mul_le_mul_right 80 h2s
      have h2 := Nat.div_add_mod (7 * k) 80; rw [Nat.mul_comm] at h2; omega
    have hA_avoid : Avoidable H (69 * k / 80 + 1) := avoid_of_le havoid (by omega)
    rcases hgap g.A3 A4 g.h3 h4 with hr0s | hr0b
    · rcases hgap g.A2 A4 g.h2 h4 with hr1s | hr1b
      · -- R0 ≤ 7/80, R1 ≤ 7/80, R2 ≤ 1: masks (4, 4, 3)!
        have hr2_80 : (interL g.Q2 A4).length * 80 ≤ 80 * k := by
          rw [Nat.mul_comm 80 k]; exact Nat.mul_le_mul_right 80 (by omega)
        exact adaptive_3bin_hall_contradiction (S := 80) (A := 69)
          (p0 := 7) (p1 := 7) (p2 := 7) (r0 := 7) (r1 := 7) (r2 := 80) (m0 := 4) (m1 := 4) (m2 := 3)
          (by omega) hu hprop hA_avoid g h4 hA4_P0 hA4_P1 hA4_P2
          hP0_80 hP1_80 hP2_80 (by rw [hlenR0]; exact hr0s) (by rw [hlenR1]; exact hr1s) hr2_80 (by decide)
      · -- R0 ≤ 7/80, R1 ≤ 1, R2 ≤ 7/80 (since R1 + R2 ≤ k and 2*21 > 40): masks (4, 3, 4)!
        have hr2s : (interL g.Q2 A4).length * 80 ≤ 7 * k := by
          rcases hgap g.A1 A4 g.h1 h4 with h | h
          · rw [hlenR2]; exact h
          · rw [← hlenR1] at hr1b; rw [← hlenR2] at h; omega
        have hr1_80 : (interL g.Q1 A4).length * 80 ≤ 80 * k := by
          rw [Nat.mul_comm 80 k]; exact Nat.mul_le_mul_right 80 (by omega)
        exact adaptive_3bin_hall_contradiction (S := 80) (A := 69)
          (p0 := 7) (p1 := 7) (p2 := 7) (r0 := 7) (r1 := 80) (r2 := 7) (m0 := 4) (m1 := 3) (m2 := 4)
          (by omega) hu hprop hA_avoid g h4 hA4_P0 hA4_P1 hA4_P2
          hP0_80 hP1_80 hP2_80 (by rw [hlenR0]; exact hr0s) hr1_80 hr2s (by decide)
    · -- R0 > 7/80 => R1 ≤ 7/80 and R2 ≤ 7/80: masks (3, 4, 4)!
      have hr1s : (interL g.Q1 A4).length * 80 ≤ 7 * k := by
        rcases hgap g.A2 A4 g.h2 h4 with h | h
        · rw [hlenR1]; exact h
        · rw [← hlenR0] at hr0b; rw [← hlenR1] at h; omega
      have hr2s : (interL g.Q2 A4).length * 80 ≤ 7 * k := by
        rcases hgap g.A1 A4 g.h1 h4 with h | h
        · rw [hlenR2]; exact h
        · rw [← hlenR0] at hr0b; rw [← hlenR2] at h; omega
      have hr0_80 : (interL g.Q0 A4).length * 80 ≤ 80 * k := by
        rw [Nat.mul_comm 80 k]; exact Nat.mul_le_mul_right 80 (by omega)
      exact adaptive_3bin_hall_contradiction (S := 80) (A := 69)
        (p0 := 7) (p1 := 7) (p2 := 7) (r0 := 80) (r1 := 7) (r2 := 7) (m0 := 3) (m1 := 4) (m2 := 4)
        (by omega) hu hprop hA_avoid g h4 hA4_P0 hA4_P1 hA4_P2
        hP0_80 hP1_80 hP2_80 hr0_80 hr1s hr2s (by decide)
  -- Subcase 4b handler: given a good triple `t` with |P0| ≥ 21k/40, 400*|P0| ≤ 227*k - 200*X,
  -- |P1| ≤ X, |P2| ≤ X (where X*80 ≤ 7*k and X maximizes small intersections):
  have hsub4b : ∀ (t : GoodTriple H k),
      21 * k ≤ t.P0.length * 40 →
      400 * t.P0.length ≤ 227 * k - 200 * X →
      t.P1.length ≤ X → t.P2.length ≤ X → False := by
    intro t ht0_lo ht0_hi ht1_le ht2_le
    let M := 173 * k / 200 + 1
    have hM_gt : 173 * k < 200 * M := by
      have hd := Nat.div_add_mod (173 * k) 200
      have hm := Nat.mod_lt (173 * k) (by omega : 200 > 0)
      omega
    -- Step 1: Build B1' ⊇ P0 ∪ P1 ∪ P2 plus padding from Q0 up to size M!
    have hPsum_le : t.P0.length + t.P1.length + t.P2.length ≤ M := by omega
    let padN := min t.Q0.length (M - (t.P0.length + t.P1.length + t.P2.length))
    obtain ⟨Pad, hPad_nd, hPad_len, hPad_sub⟩ :=
      exists_subset_of_length (n := padN) (t.Q0_nodup hu) (Nat.min_le_left _ _)
    let B1' := unionAll [t.P0, t.P1, t.P2, Pad]
    have hB1'nd : B1'.Nodup := by
      apply nodup_unionAll; intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · exact t.P0_nodup hu
      · exact t.P1_nodup hu
      · exact t.P2_nodup hu
      · exact hPad_nd
    have hB1'len : B1'.length ≤ 173 * k / 200 + 10 := by
      have h1u := length_unionAll_le [t.P0, t.P1, t.P2, Pad]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h1u
      have hpmin : padN ≤ M - (t.P0.length + t.P1.length + t.P2.length) := Nat.min_le_right _ _
      have hB : B1'.length ≤ t.P0.length + t.P1.length + t.P2.length + Pad.length := by
        dsimp only [B1']; omega
      dsimp only [M] at hPsum_le hpmin ⊢
      omega
    obtain ⟨A4, h4, hA4miss⟩ := havoid B1' hB1'nd hB1'len
    have hA4_P0 : ∀ x, x ∈ t.P0 → x ∉ A4 := fun x hx => hA4miss x (mem_unionAll.mpr ⟨t.P0, by simp, hx⟩)
    have hA4_P1 : ∀ x, x ∈ t.P1 → x ∉ A4 := fun x hx => hA4miss x (mem_unionAll.mpr ⟨t.P1, by simp, hx⟩)
    have hA4_P2 : ∀ x, x ∈ t.P2 → x ∉ A4 := fun x hx => hA4miss x (mem_unionAll.mpr ⟨t.P2, by simp, hx⟩)
    have hA4_Pad : ∀ x, x ∈ Pad → x ∉ A4 := fun x hx => hA4miss x (mem_unionAll.mpr ⟨Pad, by simp, hx⟩)
    let C1 := interL t.Q2 A4 -- = A1 ∩ A4
    let C2 := interL t.Q1 A4 -- = A2 ∩ A4
    let C3 := interL t.Q0 A4 -- = A3 ∩ A4
    -- |C1| ≤ k - |P0| ≤ 19k/40 < 21k/40 => |C1| ≤ X
    have hC1_eq : C1.length = (interL t.A1 A4).length := by
      apply length_eq_of_nodup_iff (nodup_interL (t.Q2_nodup hu)) (nodup_interL (hu t.A1 t.h1).1)
      intro x; simp only [mem_interL, GoodTriple.Q2, mem_diffL, mem_unionL]
      exact ⟨fun ⟨⟨h, _⟩, h4x⟩ => ⟨h, h4x⟩, fun ⟨h, h4x⟩ => ⟨⟨h, fun o => o.elim
        (fun hx2 => hA4_P0 x (mem_interL.mpr ⟨h, hx2⟩) h4x)
        (fun hx3 => hA4_P1 x (mem_interL.mpr ⟨h, hx3⟩) h4x)⟩, h4x⟩⟩
    have hC2_eq : C2.length = (interL t.A2 A4).length := by
      apply length_eq_of_nodup_iff (nodup_interL (t.Q1_nodup hu)) (nodup_interL (hu t.A2 t.h2).1)
      intro x; simp only [mem_interL, GoodTriple.Q1, mem_diffL, mem_unionL]
      exact ⟨fun ⟨⟨h, _⟩, h4x⟩ => ⟨h, h4x⟩, fun ⟨h, h4x⟩ => ⟨⟨h, fun o => o.elim
        (fun hx1 => hA4_P0 x (mem_interL.mpr ⟨hx1, h⟩) h4x)
        (fun hx3 => hA4_P2 x (mem_interL.mpr ⟨h, hx3⟩) h4x)⟩, h4x⟩⟩
    have hC1_le : C1.length ≤ X := by
      have h1q := t.len_P0_add_P1_add_Q2 hu
      have h2q : C1.length ≤ t.Q2.length := by
        have := length_interL_add_diffL t.Q2 A4; dsimp only [C1]; omega
      rcases hgap' t.A1 A4 t.h1 h4 with hs | hb
      · rw [hC1_eq]; exact hXmax t.A1 A4 t.h1 h4 hs
      · rw [← hC1_eq] at hb; omega
    have hC2_le : C2.length ≤ X := by
      have h1q := t.len_P0_add_P2_add_Q1 hu
      have h2q : C2.length ≤ t.Q1.length := by
        have := length_interL_add_diffL t.Q1 A4; dsimp only [C2]; omega
      rcases hgap' t.A2 A4 t.h2 h4 with hs | hb
      · rw [hC2_eq]; exact hXmax t.A2 A4 t.h2 h4 hs
      · rw [← hC2_eq] at hb; omega
    have hC3_le : C3.length ≤ t.Q0.length - padN := by
      have hsub : ∀ x, x ∈ C3 → x ∈ diffL t.Q0 Pad := by
        intro x hx
        have ⟨hxQ, hx4⟩ := mem_interL.mp hx
        exact mem_diffL.mpr ⟨hxQ, fun hxP => hA4_Pad x hxP hx4⟩
      have hle := length_sublist_le_of_nodup (nodup_interL (t.Q0_nodup hu)) hsub
      have hdu := length_interL_add_diffL t.Q0 Pad
      have hiP : (interL t.Q0 Pad).length = Pad.length := by
        apply length_eq_of_nodup_iff (nodup_interL (t.Q0_nodup hu)) hPad_nd
        intro x; simp only [mem_interL]; exact ⟨And.right, fun h => ⟨hPad_sub x h, h⟩⟩
      dsimp only [C3] at hle ⊢
      omega
    have hQ0_len := t.len_P1_add_P2_add_Q0 hu
    let F2 := unionAll [t.P0, t.P1, C2]
    let F3 := unionAll [t.P0, t.P2, C1]
    let F4 := t.P0
    have hF2nd : F2.Nodup := by
      apply nodup_unionAll; intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact t.P0_nodup hu
      · exact t.P1_nodup hu
      · exact nodup_interL (t.Q1_nodup hu)
    have hF3nd : F3.Nodup := by
      apply nodup_unionAll; intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact t.P0_nodup hu
      · exact t.P2_nodup hu
      · exact nodup_interL (t.Q2_nodup hu)
    have hF2len : F2.length ≤ t.P0.length + 2 * X := by
      have h1u := length_unionAll_le [t.P0, t.P1, C2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h1u
      have hF : F2.length ≤ t.P0.length + t.P1.length + C2.length := by dsimp only [F2]; omega
      omega
    have hF3len : F3.length ≤ t.P0.length + 2 * X := by
      have h1u := length_unionAll_le [t.P0, t.P2, C1]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h1u
      have hF : F3.length ≤ t.P0.length + t.P2.length + C1.length := by dsimp only [F3]; omega
      omega
    have hF2M : F2.length ≤ M := by omega
    have hF3M : F3.length ≤ M := by omega
    have hF4M : F4.length ≤ M := by dsimp only [F4]; omega
    have hC3_fits : C3.length ≤ (M - F2.length) + (M - F3.length) + (M - F4.length) := by
      dsimp only [padN] at hC3_le
      by_cases hmin : t.Q0.length ≤ M - (t.P0.length + t.P1.length + t.P2.length)
      · rw [Nat.min_eq_left hmin] at hC3_le
        omega
      · rw [Nat.min_eq_right (Nat.le_of_not_le hmin)] at hC3_le
        have h4M : 4 * t.P0.length + k + 4 * X ≤ 4 * M := by omega
        dsimp only [F4]
        omega
    let capsC3 := [M - F2.length, M - F3.length, M - F4.length]
    let chC3 := chunkList C3 capsC3
    have hchC3_len : chC3.length = 3 := by simp [chC3, chunkList_length, capsC3]
    let E2 := chC3[0]'(by omega)
    let E3 := chC3[1]'(by omega)
    let E4 := chC3[2]'(by omega)
    let B2' := unionL F2 E2
    let B3' := unionL F3 E3
    let B4' := unionL F4 E4
    have hB2'nd : B2'.Nodup := nodup_unionL hF2nd (chunkList_nodup (nodup_interL (t.Q0_nodup hu)) capsC3 _ (List.getElem_mem _))
    have hB3'nd : B3'.Nodup := nodup_unionL hF3nd (chunkList_nodup (nodup_interL (t.Q0_nodup hu)) capsC3 _ (List.getElem_mem _))
    have hB4'nd : B4'.Nodup := nodup_unionL (t.P0_nodup hu) (chunkList_nodup (nodup_interL (t.Q0_nodup hu)) capsC3 _ (List.getElem_mem _))
    have hB2'len : B2'.length ≤ 173 * k / 200 + 10 := by
      have h1u : B2'.length ≤ F2.length + E2.length := length_unionL_le F2 E2
      have h2u : E2.length ≤ M - F2.length := by
        simpa [E2, chC3, capsC3] using chunkList_get_length_le C3 capsC3 0 (by simp [capsC3])
      dsimp only [M] at h2u hF2M; omega
    have hB3'len : B3'.length ≤ 173 * k / 200 + 10 := by
      have h1u : B3'.length ≤ F3.length + E3.length := length_unionL_le F3 E3
      have h2u : E3.length ≤ M - F3.length := by
        simpa [E3, chC3, capsC3] using chunkList_get_length_le C3 capsC3 1 (by simp [capsC3])
      dsimp only [M] at h2u hF3M; omega
    have hB4'len : B4'.length ≤ 173 * k / 200 + 10 := by
      have h1u : B4'.length ≤ F4.length + E4.length := length_unionL_le F4 E4
      have h2u : E4.length ≤ M - F4.length := by
        simpa [E4, chC3, capsC3] using chunkList_get_length_le C3 capsC3 2 (by simp [capsC3])
      dsimp only [M] at h2u hF4M; omega
    obtain ⟨A5, h5, hA5miss⟩ := havoid B2' hB2'nd hB2'len
    obtain ⟨A6, h6, hA6miss⟩ := havoid B3' hB3'nd hB3'len
    obtain ⟨A7, h7, hA7miss⟩ := havoid B4' hB4'nd hB4'len
    let tup : Fin 7 → List α := fun i =>
      match i.val with
      | 0 => t.A1 | 1 => t.A2 | 2 => t.A3 | 3 => A4 | 4 => A5 | 5 => A6 | _ => A7
    have htupH : ∀ i : Fin 7, H (tup i) := by
      intro i
      match i with
      | ⟨0, _⟩ => exact t.h1 | ⟨1, _⟩ => exact t.h2 | ⟨2, _⟩ => exact t.h3
      | ⟨3, _⟩ => exact h4 | ⟨4, _⟩ => exact h5 | ⟨5, _⟩ => exact h6 | ⟨6, _⟩ => exact h7
    obtain ⟨u, v, huv⟩ := hprop tup htupH
    have hu1 : u ∈ t.A1 ∨ v ∈ t.A1 := by simpa [tup] using huv ⟨0, by omega⟩
    have hu2 : u ∈ t.A2 ∨ v ∈ t.A2 := by simpa [tup] using huv ⟨1, by omega⟩
    have hu3 : u ∈ t.A3 ∨ v ∈ t.A3 := by simpa [tup] using huv ⟨2, by omega⟩
    have hu4 : u ∈ A4 ∨ v ∈ A4 := by simpa [tup] using huv ⟨3, by omega⟩
    have hu5 : u ∈ A5 ∨ v ∈ A5 := by simpa [tup] using huv ⟨4, by omega⟩
    have hu6 : u ∈ A6 ∨ v ∈ A6 := by simpa [tup] using huv ⟨5, by omega⟩
    have hu7 : u ∈ A7 ∨ v ∈ A7 := by simpa [tup] using huv ⟨6, by omega⟩
    have hkill_P0_C3 : ∀ {a b_ : α}, a ∈ t.P0 → b_ ∈ C3 → (a = u ∧ b_ = v ∨ a = v ∧ b_ = u) → False := by
      intro a b_ ha hb hab
      obtain ⟨idx, hidx, hmem⟩ := chunkList_cover capsC3
        (by simp only [capsC3, List.sum_cons, List.sum_nil, Nat.add_zero]; omega) hb
      simp only [capsC3, List.length_cons, List.length_nil] at hidx
      have ha2 : a ∈ B2' := mem_unionL.mpr (Or.inl (mem_unionAll.mpr ⟨t.P0, by simp, ha⟩))
      have ha3 : a ∈ B3' := mem_unionL.mpr (Or.inl (mem_unionAll.mpr ⟨t.P0, by simp, ha⟩))
      have ha4 : a ∈ B4' := mem_unionL.mpr (Or.inl ha)
      match idx with
      | 0 =>
        have hb2 : b_ ∈ B2' := mem_unionL.mpr (Or.inr hmem)
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu5.elim (hA5miss _ ha2) (hA5miss _ hb2)
        · exact hu5.elim (hA5miss _ hb2) (hA5miss _ ha2)
      | 1 =>
        have hb3 : b_ ∈ B3' := mem_unionL.mpr (Or.inr hmem)
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu6.elim (hA6miss _ ha3) (hA6miss _ hb3)
        · exact hu6.elim (hA6miss _ hb3) (hA6miss _ ha3)
      | 2 =>
        have hb4 : b_ ∈ B4' := mem_unionL.mpr (Or.inr hmem)
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu7.elim (hA7miss _ ha4) (hA7miss _ hb4)
        · exact hu7.elim (hA7miss _ hb4) (hA7miss _ ha4)
      | idx + 3 => omega
    rcases t.classify_2transversal hu1 hu2 hu3 with
      ⟨huP0, hvP1 | hvP2 | hvQ0⟩ | ⟨hvP0, huP1 | huP2 | huQ0⟩ |
      ⟨huP1, hvP2 | hvQ1⟩ | ⟨hvP1, huP2 | huQ1⟩ |
      ⟨huP2, hvQ2⟩ | ⟨hvP2, huQ2⟩
    · exact hu4.elim (hA4_P0 _ huP0) (hA4_P1 _ hvP1)
    · exact hu4.elim (hA4_P0 _ huP0) (hA4_P2 _ hvP2)
    · rcases hu4 with hu4 | hv4
      · exact hA4_P0 u huP0 hu4
      · exact hkill_P0_C3 huP0 (mem_interL.mpr ⟨hvQ0, hv4⟩) (Or.inl ⟨rfl, rfl⟩)
    · exact hu4.elim (hA4_P1 _ huP1) (hA4_P0 _ hvP0)
    · exact hu4.elim (hA4_P2 _ huP2) (hA4_P0 _ hvP0)
    · rcases hu4 with hu4 | hv4
      · exact hkill_P0_C3 hvP0 (mem_interL.mpr ⟨huQ0, hu4⟩) (Or.inr ⟨rfl, rfl⟩)
      · exact hA4_P0 v hvP0 hv4
    · exact hu4.elim (hA4_P1 _ huP1) (hA4_P2 _ hvP2)
    · rcases hu4 with hu4 | hv4
      · exact hA4_P1 u huP1 hu4
      · have huB2 : u ∈ B2' := mem_unionL.mpr (Or.inl (mem_unionAll.mpr ⟨t.P1, by simp, huP1⟩))
        have hvB2 : v ∈ B2' := mem_unionL.mpr (Or.inl (mem_unionAll.mpr ⟨C2, by simp, mem_interL.mpr ⟨hvQ1, hv4⟩⟩))
        exact hu5.elim (hA5miss _ huB2) (hA5miss _ hvB2)
    · exact hu4.elim (hA4_P2 _ huP2) (hA4_P1 _ hvP1)
    · rcases hu4 with hu4 | hv4
      · have hvB2 : v ∈ B2' := mem_unionL.mpr (Or.inl (mem_unionAll.mpr ⟨t.P1, by simp, hvP1⟩))
        have huB2 : u ∈ B2' := mem_unionL.mpr (Or.inl (mem_unionAll.mpr ⟨C2, by simp, mem_interL.mpr ⟨huQ1, hu4⟩⟩))
        exact hu5.elim (hA5miss _ huB2) (hA5miss _ hvB2)
      · exact hA4_P1 v hvP1 hv4
    · rcases hu4 with hu4 | hv4
      · exact hA4_P2 u huP2 hu4
      · have huB3 : u ∈ B3' := mem_unionL.mpr (Or.inl (mem_unionAll.mpr ⟨t.P2, by simp, huP2⟩))
        have hvB3 : v ∈ B3' := mem_unionL.mpr (Or.inl (mem_unionAll.mpr ⟨C1, by simp, mem_interL.mpr ⟨hvQ2, hv4⟩⟩))
        exact hu6.elim (hA6miss _ huB3) (hA6miss _ hvB3)
    · rcases hu4 with hu4 | hv4
      · have hvB3 : v ∈ B3' := mem_unionL.mpr (Or.inl (mem_unionAll.mpr ⟨t.P2, by simp, hvP2⟩))
        have huB3 : u ∈ B3' := mem_unionL.mpr (Or.inl (mem_unionAll.mpr ⟨C1, by simp, mem_interL.mpr ⟨huQ2, hu4⟩⟩))
        exact hu6.elim (hA6miss _ huB3) (hA6miss _ hvB3)
      · exact hA4_P2 v hvP2 hv4
  -- Dispatch between Subcase 4a and Subcase 4b (reordering g's edges so big pair is P0)!
  rcases hgap' g.A1 g.A3 g.h1 g.h3 with h1s | h1b
  · rcases hgap' g.A2 g.A3 g.h2 g.h3 with h2s | h2b
    · exact hsub4a h1s h2s
    · -- g.P2 = A3 ∩ A2 is big (≥ 21k/40), g.P1 ≤ X, g.P0 = X: permute (g.A2, g.A3, g.A1)
      let t : GoodTriple H k := ⟨g.A2, g.A3, g.A1, g.h2, g.h3, g.h1,
        fun x h2 h3 h1 => g.disj3 x h1 h2 h3⟩
      have hP0 : t.P0.length = g.P2.length := rfl
      have hP1 : t.P1.length = X := by
        dsimp only [t, GoodTriple.P1, X]; rw [hg1, hg2]; exact length_interL_comm (hu A3 h3).1 (hu A1 h1).1
      have hP2 : t.P2.length ≤ X := by
        dsimp only [t, GoodTriple.P2]
        rw [length_interL_comm (hu g.A3 g.h3).1 (hu g.A1 g.h1).1]
        exact hXmax g.A1 g.A3 g.h1 g.h3 h1s
      exact hsub4b t (by rw [hP0]; exact h2b) (by rw [hP0]; exact hP2_ub) (by rw [hP1]; exact Nat.le_refl _) hP2
  · -- g.P1 = A1 ∩ A2 is big (≥ 21k/40) => g.P2 ≤ X (since |P1| + |P2| ≤ k and 2*21 > 40)
    have h2s : g.P2.length ≤ Xmax := by
      rcases hgap' g.A2 g.A3 g.h2 g.h3 with hs | hb
      · exact hs
      · dsimp only [GoodTriple.P1, GoodTriple.P2] at hP12_sum; omega
    let t : GoodTriple H k := ⟨g.A1, g.A3, g.A2, g.h1, g.h3, g.h2,
      fun x h1 h3 h2 => g.disj3 x h1 h2 h3⟩
    have hP0 : t.P0.length = g.P1.length := rfl
    have hP1 : t.P1.length = X := by simp [t, GoodTriple.P1, hg1, hg2, X]
    have hP2 : t.P2.length ≤ X := by
      dsimp only [t, GoodTriple.P2]
      rw [length_interL_comm (hu g.A3 g.h3).1 (hu g.A2 g.h2).1]
      exact hXmax g.A2 g.A3 g.h2 g.h3 h2s
    exact hsub4b t (by rw [hP0]; exact h1b) (by rw [hP0]; exact hP1_ub) (by rw [hP1]; exact Nat.le_refl _) hP2

end Erdos644
