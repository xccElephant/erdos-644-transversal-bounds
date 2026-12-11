/-
  Erdos644/StaticTemplates.lean
  Single-mask B-bin static covering (used for both r=7 and r=8) and
  multi-mask 4-bin direct primal 8-corner static covering (used for r=7).
-/
import Erdos644.Basic

namespace Erdos644

/-! ### Helper arithmetic and list-sum lemmas -/

theorem list_sum_append (l1 l2 : List Nat) : (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with
  | nil => simp
  | cons a t ih => simp only [List.cons_append, List.sum_cons, ih]; omega

theorem nat_div_le_div_right {a b c : Nat} (h : a ≤ b) : a / c ≤ b / c := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hcpos : c > 0 := Nat.pos_of_ne_zero hc
    apply (Nat.le_div_iff_mul_le hcpos).mpr
    have hd := Nat.div_add_mod a c
    have hmul : (a / c) * c ≤ a := by rw [Nat.mul_comm]; omega
    omega

theorem nat_le_of_mul_le_mul_right {a b c : Nat} (h : a * c ≤ b * c) (hc : c > 0) : a ≤ b := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c] at h
  exact Nat.le_of_mul_le_mul_left h hc

theorem sum_div_le_div_sum {d : Nat} (hd : d > 0) (l : List Nat) :
    (l.map (fun x => x / d)).sum ≤ l.sum / d := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := Nat.div_add_mod a d
    have h2 := Nat.div_add_mod t.sum d
    have hmul : (a / d + t.sum / d) * d ≤ a + t.sum := by
      rw [Nat.add_mul]
      have ha : (a / d) * d ≤ a := by rw [Nat.mul_comm]; omega
      have ht : (t.sum / d) * d ≤ t.sum := by rw [Nat.mul_comm]; omega
      omega
    have hdiv : a / d + t.sum / d ≤ (a + t.sum) / d :=
      (Nat.le_div_iff_mul_le hd).mpr hmul
    omega

theorem avoid_fin_family {α : Type} {H : List α → Prop} {B bound : Nat}
    (havoid : Avoidable H bound) (bins : Fin B → List α)
    (hnd : ∀ j, (bins j).Nodup) (hlen : ∀ j, (bins j).length ≤ bound) :
    ∃ E : Fin B → List α, (∀ j, H (E j)) ∧ (∀ j x, x ∈ bins j → x ∉ E j) := by
  have hall : ∀ j : Fin B, ∃ A : List α, H A ∧ ∀ x, x ∈ bins j → x ∉ A :=
    fun j => havoid (bins j) (hnd j) (hlen j)
  exact ⟨fun j => Classical.choose (hall j),
    fun j => (Classical.choose_spec (hall j)).1,
    fun j => (Classical.choose_spec (hall j)).2⟩

def mkTuple3 {α : Type} (A1 A2 A3 : List α) {B : Nat} (E : Fin B → List α) :
    Fin (B + 3) → List α :=
  fun i =>
    if h : i.val < B then E ⟨i.val, h⟩
    else if i.val = B then A1
    else if i.val = B + 1 then A2
    else A3

theorem mkTuple3_H {α : Type} {H : List α → Prop} {A1 A2 A3 : List α} {B : Nat}
    {E : Fin B → List α} (h1 : H A1) (h2 : H A2) (h3 : H A3) (hE : ∀ j, H (E j)) :
    ∀ i : Fin (B + 3), H (mkTuple3 A1 A2 A3 E i) := by
  intro i
  simp only [mkTuple3]
  split
  · exact hE _
  · split
    · exact h1
    · split
      · exact h2
      · exact h3

theorem mkTuple3_eval_bin {α : Type} (A1 A2 A3 : List α) {B : Nat} (E : Fin B → List α)
    (j : Fin B) : mkTuple3 A1 A2 A3 E ⟨j.val, by omega⟩ = E j := by
  simp [mkTuple3, j.isLt]

theorem mkTuple3_eval_A1 {α : Type} (A1 A2 A3 : List α) {B : Nat} (E : Fin B → List α) :
    mkTuple3 A1 A2 A3 E ⟨B, by omega⟩ = A1 := by
  simp [mkTuple3]

theorem mkTuple3_eval_A2 {α : Type} (A1 A2 A3 : List α) {B : Nat} (E : Fin B → List α) :
    mkTuple3 A1 A2 A3 E ⟨B + 1, by omega⟩ = A2 := by
  simp only [mkTuple3]
  have h1 : ¬ (B + 1 < B) := by omega
  have h2 : ¬ (B + 1 = B) := by omega
  simp [h1, h2]

theorem mkTuple3_eval_A3 {α : Type} (A1 A2 A3 : List α) {B : Nat} (E : Fin B → List α) :
    mkTuple3 A1 A2 A3 E ⟨B + 2, by omega⟩ = A3 := by
  simp only [mkTuple3]
  have h1 : ¬ (B + 2 < B) := by omega
  have h2 : ¬ (B + 2 = B) := by omega
  have h3 : ¬ (B + 2 = B + 1) := by omega
  simp [h1, h2, h3]

theorem sumFin_swap {M N : Nat} (F : Fin M → Fin N → Nat) :
    sumFin (fun v => sumFin (fun j => F v j)) = sumFin (fun j => sumFin (fun v => F v j)) := by
  induction N with
  | zero => simp [sumFin, sumFin_zero]
  | succ n ih =>
    change sumFin (fun v => F v ⟨0, Nat.zero_lt_succ n⟩ + sumFin (fun j => F v j.succ)) =
      sumFin (fun v => F v ⟨0, Nat.zero_lt_succ n⟩) + sumFin (fun j => sumFin (fun v => F v j.succ))
    rw [sumFin_add, ih (fun v j => F v j.succ)]

/-! ### 1. Single-Mask `B`-Bin Static Templates (for both `B = 4` and `B = 5`) -/

def fixedLoadAt (m0 m1 m2 p0 p1 p2 j : Nat) : Nat :=
  (if hasBit m0 j then p0 else 0) +
  (if hasBit m1 j then p1 else 0) +
  (if hasBit m2 j then p2 else 0)

def fixedLoadMask (B m0 m1 m2 p0 p1 p2 uMask : Nat) : Nat :=
  sumFin (B := B) (fun j => if hasBit uMask j.val then fixedLoadAt m0 m1 m2 p0 p1 p2 j.val else 0)

def countMask (B uMask : Nat) : Nat :=
  sumFin (B := B) (fun j => if hasBit uMask j.val then 1 else 0)

def checkSingleMaskHall (B m0 m1 m2 p0 p1 p2 q0 q1 q2 A : Nat) : Bool :=
  (List.range B).all (fun j => decide (fixedLoadAt m0 m1 m2 p0 p1 p2 j ≤ A)) &&
  decide (q0 + fixedLoadMask B m0 m1 m2 p0 p1 p2 m0 ≤ countMask B m0 * A) &&
  decide (q1 + fixedLoadMask B m0 m1 m2 p0 p1 p2 m1 ≤ countMask B m1 * A) &&
  decide (q2 + fixedLoadMask B m0 m1 m2 p0 p1 p2 m2 ≤ countMask B m2 * A) &&
  decide (q0 + q1 + fixedLoadMask B m0 m1 m2 p0 p1 p2 (m0 ||| m1) ≤ countMask B (m0 ||| m1) * A) &&
  decide (q0 + q2 + fixedLoadMask B m0 m1 m2 p0 p1 p2 (m0 ||| m2) ≤ countMask B (m0 ||| m2) * A) &&
  decide (q1 + q2 + fixedLoadMask B m0 m1 m2 p0 p1 p2 (m1 ||| m2) ≤ countMask B (m1 ||| m2) * A) &&
  decide (q0 + q1 + q2 + fixedLoadMask B m0 m1 m2 p0 p1 p2 (m0 ||| m1 ||| m2) ≤
    countMask B (m0 ||| m1 ||| m2) * A)

def checkSingleMaskBox (B m0 m1 m2 x0 x1 b0 b1 c0 c1 S A : Nat) : Bool :=
  decide (m0 > 0) && decide (m0 < 2 ^ B) &&
  decide (m1 > 0) && decide (m1 < 2 ^ B) &&
  decide (m2 > 0) && decide (m2 < 2 ^ B) &&
  decide ((m0 &&& m1) ≠ 0) &&
  decide ((m0 &&& m2) ≠ 0) &&
  decide ((m1 &&& m2) ≠ 0) &&
  (List.range 8).all (fun vi =>
    let xv := if vi / 4 == 0 then x0 else x1
    let bv := if (vi / 2) % 2 == 0 then b0 else b1
    let cv := if vi % 2 == 0 then c0 else c1
    checkSingleMaskHall B m0 m1 m2 xv bv cv (S - (bv + cv)) (S - (xv + cv)) (S - (xv + bv)) A)

theorem all_range_iff {n : Nat} {p : Nat → Bool} :
    (List.range n).all p = true ↔ ∀ i : Fin n, p i.val = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i
    exact h i.val (List.mem_range.mpr i.isLt)
  · intro h x hx
    exact h ⟨x, List.mem_range.mp hx⟩

private theorem fixedLoadAt_mul_sumFin {m0 m1 m2 : Nat} (lam px pb pc : Fin 8 → Nat) (j : Nat) :
    sumFin (fun v => lam v * fixedLoadAt m0 m1 m2 (px v) (pb v) (pc v) j) =
      (if hasBit m0 j then sumFin (fun v => lam v * px v) else 0) +
      (if hasBit m1 j then sumFin (fun v => lam v * pb v) else 0) +
      (if hasBit m2 j then sumFin (fun v => lam v * pc v) else 0) := by
  simp only [fixedLoadAt, Nat.mul_add, sumFin_add]
  congr 1
  · congr 1
    · cases hasBit m0 j <;> simp [sumFin_zero]
    · cases hasBit m1 j <;> simp [sumFin_zero]
  · cases hasBit m2 j <;> simp [sumFin_zero]

private theorem fixedLoadMask_mul_sumFin {B m0 m1 m2 uMask : Nat}
    (lam px pb pc : Fin 8 → Nat) :
    sumFin (fun v => lam v * fixedLoadMask B m0 m1 m2 (px v) (pb v) (pc v) uMask) =
      sumFin (B := B) (fun j =>
        if hasBit uMask j.val then
          (if hasBit m0 j.val then sumFin (fun v => lam v * px v) else 0) +
          (if hasBit m1 j.val then sumFin (fun v => lam v * pb v) else 0) +
          (if hasBit m2 j.val then sumFin (fun v => lam v * pc v) else 0)
        else 0) := by
  have h1 : (fun v : Fin 8 => lam v * fixedLoadMask B m0 m1 m2 (px v) (pb v) (pc v) uMask) =
      (fun v => sumFin (B := B) (fun j =>
        lam v * (if hasBit uMask j.val then fixedLoadAt m0 m1 m2 (px v) (pb v) (pc v) j.val else 0))) := by
    funext v
    simp only [fixedLoadMask, sumFin_mul_left]
  rw [h1, sumFin_swap]
  apply sumFin_congr
  intro j
  cases hb : hasBit uMask j.val
  · simp [sumFin_zero]
  · simpa using fixedLoadAt_mul_sumFin lam px pb pc j.val

private theorem fixedLoadMask_scaled {B m0 m1 m2 uMask k S x b c : Nat}
    (lam : Fin 8 → Nat) (x0 x1 b0 b1 c0 c1 : Nat)
    (hEx : sumFin (fun v => lam v * cornerX x0 x1 v) * k = sumFin lam * (x * S))
    (hEb : sumFin (fun v => lam v * cornerB b0 b1 v) * k = sumFin lam * (b * S))
    (hEc : sumFin (fun v => lam v * cornerC c0 c1 v) * k = sumFin lam * (c * S)) :
    sumFin (fun v => lam v * fixedLoadMask B m0 m1 m2
      (cornerX x0 x1 v) (cornerB b0 b1 v) (cornerC c0 c1 v) uMask) * k =
    sumFin lam * (fixedLoadMask B m0 m1 m2 x b c uMask * S) := by
  rw [fixedLoadMask_mul_sumFin, ← sumFin_mul_right]
  rw [fixedLoadMask, ← sumFin_mul_right (c := S), ← sumFin_mul_left (sumFin lam)]
  apply sumFin_congr
  intro j
  cases hasBit uMask j.val
  · simp
  · simp only [↓reduceIte, fixedLoadAt, Nat.add_mul, Nat.mul_add]
    have h0 : (if hasBit m0 j.val then sumFin (fun v => lam v * cornerX x0 x1 v) else 0) * k =
        sumFin lam * ((if hasBit m0 j.val then x else 0) * S) := by
      cases hasBit m0 j.val <;> simp [hEx]
    have h1 : (if hasBit m1 j.val then sumFin (fun v => lam v * cornerB b0 b1 v) else 0) * k =
        sumFin lam * ((if hasBit m1 j.val then b else 0) * S) := by
      cases hasBit m1 j.val <;> simp [hEb]
    have h2 : (if hasBit m2 j.val then sumFin (fun v => lam v * cornerC c0 c1 v) else 0) * k =
        sumFin lam * ((if hasBit m2 j.val then c else 0) * S) := by
      cases hasBit m2 j.val <;> simp [hEc]
    rw [h0, h1, h2]

theorem single_mask_static_contradiction {α : Type} [DecidableEq α]
    {H : List α → Prop} {k B S A m0 m1 m2 x0 x1 b0 b1 c0 c1 : Nat}
    (hS : S > 0)
    (hu : IsKUniform H k) (hprop : HasProp2 H (B + 3))
    (havoid : Avoidable H (A * k / S + 1))
    (g : GoodTriple H k)
    (hx0 : x0 * k ≤ g.P0.length * S) (hx1 : g.P0.length * S ≤ x1 * k)
    (hb0 : b0 * k ≤ g.P1.length * S) (hb1 : g.P1.length * S ≤ b1 * k)
    (hc0 : c0 * k ≤ g.P2.length * S) (hc1 : g.P2.length * S ≤ c1 * k)
    (hcheck : checkSingleMaskBox B m0 m1 m2 x0 x1 b0 b1 c0 c1 S A = true) : False := by
  simp only [checkSingleMaskBox, Bool.and_eq_true, decide_eq_true_eq, all_range_iff] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_hm0pos, hm0lt⟩, _hm1pos⟩, hm1lt⟩, _hm2pos⟩, _hm2lt⟩, h01⟩, h02⟩, h12⟩, hcorners⟩
  let x := g.P0.length
  let b := g.P1.length
  let c := g.P2.length
  have hq0eq : g.Q0.length = k - (b + c) := by have := g.len_P1_add_P2_add_Q0 hu; omega
  have hq1eq : g.Q1.length = k - (x + c) := by have := g.len_P0_add_P2_add_Q1 hu; omega
  have hq2eq : g.Q2.length = k - (x + b) := by have := g.len_P0_add_P1_add_Q2 hu; omega
  obtain ⟨lam, hQpos, hEx, hEb, hEc, hCq0, hCq1, hCq2⟩ :=
    trilinear_8corner hx0 hx1 hb0 hb1 hc0 hc1
  let M := A * k / S + 1
  have hAk_lt_MS : A * k < M * S := by
    have hd := Nat.div_add_mod (A * k) S
    have hm := Nat.mod_lt (A * k) hS
    have hsm : M * S = S * (A * k / S) + S := by
      dsimp only [M]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (A * k / S) S]
    omega
  have hcorner : ∀ v : Fin 8,
      (∀ j : Fin B, fixedLoadAt m0 m1 m2 (cornerX x0 x1 v) (cornerB b0 b1 v) (cornerC c0 c1 v) j.val ≤ A) ∧
      (S - (cornerB b0 b1 v + cornerC c0 c1 v)) +
        fixedLoadMask B m0 m1 m2 (cornerX x0 x1 v) (cornerB b0 b1 v) (cornerC c0 c1 v) m0 ≤
        countMask B m0 * A ∧
      (S - (cornerX x0 x1 v + cornerC c0 c1 v)) +
        fixedLoadMask B m0 m1 m2 (cornerX x0 x1 v) (cornerB b0 b1 v) (cornerC c0 c1 v) m1 ≤
        countMask B m1 * A ∧
      (S - (cornerX x0 x1 v + cornerB b0 b1 v)) +
        fixedLoadMask B m0 m1 m2 (cornerX x0 x1 v) (cornerB b0 b1 v) (cornerC c0 c1 v) m2 ≤
        countMask B m2 * A ∧
      (S - (cornerB b0 b1 v + cornerC c0 c1 v)) + (S - (cornerX x0 x1 v + cornerC c0 c1 v)) +
        fixedLoadMask B m0 m1 m2 (cornerX x0 x1 v) (cornerB b0 b1 v) (cornerC c0 c1 v) (m0 ||| m1) ≤
        countMask B (m0 ||| m1) * A ∧
      (S - (cornerB b0 b1 v + cornerC c0 c1 v)) + (S - (cornerX x0 x1 v + cornerB b0 b1 v)) +
        fixedLoadMask B m0 m1 m2 (cornerX x0 x1 v) (cornerB b0 b1 v) (cornerC c0 c1 v) (m0 ||| m2) ≤
        countMask B (m0 ||| m2) * A ∧
      (S - (cornerX x0 x1 v + cornerC c0 c1 v)) + (S - (cornerX x0 x1 v + cornerB b0 b1 v)) +
        fixedLoadMask B m0 m1 m2 (cornerX x0 x1 v) (cornerB b0 b1 v) (cornerC c0 c1 v) (m1 ||| m2) ≤
        countMask B (m1 ||| m2) * A ∧
      (S - (cornerB b0 b1 v + cornerC c0 c1 v)) + (S - (cornerX x0 x1 v + cornerC c0 c1 v)) +
        (S - (cornerX x0 x1 v + cornerB b0 b1 v)) +
        fixedLoadMask B m0 m1 m2 (cornerX x0 x1 v) (cornerB b0 b1 v) (cornerC c0 c1 v) (m0 ||| m1 ||| m2) ≤
        countMask B (m0 ||| m1 ||| m2) * A := by
    intro v
    have hv := hcorners v
    simp only [checkSingleMaskHall, Bool.and_eq_true, decide_eq_true_eq, all_range_iff] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨hf, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨hf, h1, h2, h3, h4, h5, h6, h7⟩
  let f : Fin B → Nat := fun j => fixedLoadAt m0 m1 m2 x b c j.val
  have hf_le : ∀ j : Fin B, f j ≤ M := by
    intro j
    have hsum_le : sumFin (fun v => lam v *
        fixedLoadAt m0 m1 m2 (cornerX x0 x1 v) (cornerB b0 b1 v) (cornerC c0 c1 v) j.val) ≤
        sumFin lam * A := by
      rw [← sumFin_mul_right]
      exact sumFin_le (fun v => Nat.mul_le_mul_left (lam v) ((hcorner v).1 j))
    have hlhs : sumFin (fun v => lam v *
        fixedLoadAt m0 m1 m2 (cornerX x0 x1 v) (cornerB b0 b1 v) (cornerC c0 c1 v) j.val) * k =
        sumFin lam * (f j * S) := by
      rw [fixedLoadAt_mul_sumFin]
      simp only [f, fixedLoadAt, Nat.add_mul, Nat.mul_add]
      have e0 : (if hasBit m0 j.val then sumFin (fun v => lam v * cornerX x0 x1 v) else 0) * k =
          sumFin lam * ((if hasBit m0 j.val then x else 0) * S) := by
        cases hasBit m0 j.val <;> simp [hEx, x]
      have e1 : (if hasBit m1 j.val then sumFin (fun v => lam v * cornerB b0 b1 v) else 0) * k =
          sumFin lam * ((if hasBit m1 j.val then b else 0) * S) := by
        cases hasBit m1 j.val <;> simp [hEb, b]
      have e2 : (if hasBit m2 j.val then sumFin (fun v => lam v * cornerC c0 c1 v) else 0) * k =
          sumFin lam * ((if hasBit m2 j.val then c else 0) * S) := by
        cases hasBit m2 j.val <;> simp [hEc, c]
      rw [e0, e1, e2]
    have hmul : sumFin lam * (f j * S) ≤ sumFin lam * (A * k) := by
      rw [← hlhs, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right k hsum_le
    have hfjS : f j * S ≤ A * k := Nat.le_of_mul_le_mul_left hmul hQpos
    have hfjM : f j * S < M * S := Nat.lt_of_le_of_lt hfjS hAk_lt_MS
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hfjM)
  let cap : Fin B → Nat := fun j => M - f j
  have hcap_eq : ∀ uMask : Nat,
      capMask cap uMask + fixedLoadMask B m0 m1 m2 x b c uMask = countMask B uMask * M := by
    intro uMask
    simp only [capMask, fixedLoadMask, countMask, ← sumFin_add, ← sumFin_mul_right]
    apply sumFin_congr
    intro j
    cases hasBit uMask j.val
    · simp
    · simp only [↓reduceIte, Nat.one_mul, cap]
      exact Nat.sub_add_cancel (hf_le j)
  have hhall_from_scaled : ∀ (qsum uMask : Nat),
      qsum * S + fixedLoadMask B m0 m1 m2 x b c uMask * S ≤ countMask B uMask * (A * k) →
      qsum ≤ capMask cap uMask := by
    intro qsum uMask hle
    have hce := hcap_eq uMask
    have h1 : (qsum + fixedLoadMask B m0 m1 m2 x b c uMask) * S ≤ countMask B uMask * (M * S) := by
      rw [Nat.add_mul]
      exact Nat.le_trans hle (Nat.mul_le_mul_left _ (Nat.le_of_lt hAk_lt_MS))
    have h2 : (qsum + fixedLoadMask B m0 m1 m2 x b c uMask) * S ≤ (countMask B uMask * M) * S := by
      rwa [Nat.mul_assoc]
    have h3 : qsum + fixedLoadMask B m0 m1 m2 x b c uMask ≤ countMask B uMask * M :=
      nat_le_of_mul_le_mul_right h2 hS
    omega
  have hlift : ∀ (qsum : Nat) (qv : Fin 8 → Nat) (uMask : Nat),
      sumFin lam * (qsum * S) ≤ sumFin (fun v => lam v * qv v) * k →
      (∀ v : Fin 8, qv v + fixedLoadMask B m0 m1 m2
        (cornerX x0 x1 v) (cornerB b0 b1 v) (cornerC c0 c1 v) uMask ≤ countMask B uMask * A) →
      qsum ≤ capMask cap uMask := by
    intro qsum qv uMask hqconv hcv
    apply hhall_from_scaled
    have hsum : sumFin (fun v => lam v * (qv v + fixedLoadMask B m0 m1 m2
        (cornerX x0 x1 v) (cornerB b0 b1 v) (cornerC c0 c1 v) uMask)) ≤
        sumFin lam * (countMask B uMask * A) := by
      rw [← sumFin_mul_right]
      exact sumFin_le (fun v => Nat.mul_le_mul_left (lam v) (hcv v))
    have hsplit : sumFin (fun v => lam v * (qv v + fixedLoadMask B m0 m1 m2
        (cornerX x0 x1 v) (cornerB b0 b1 v) (cornerC c0 c1 v) uMask)) * k =
        sumFin (fun v => lam v * qv v) * k +
        sumFin lam * (fixedLoadMask B m0 m1 m2 x b c uMask * S) := by
      simp only [Nat.mul_add, sumFin_add, Nat.add_mul]
      rw [fixedLoadMask_scaled lam x0 x1 b0 b1 c0 c1 hEx hEb hEc]
    have hmul : sumFin lam * (qsum * S + fixedLoadMask B m0 m1 m2 x b c uMask * S) ≤
        sumFin lam * (countMask B uMask * (A * k)) := by
      have hr : sumFin lam * (countMask B uMask * A) * k =
          sumFin lam * (countMask B uMask * (A * k)) := by
        simp only [Nat.mul_assoc]
      have h1 : sumFin lam * (qsum * S) + sumFin lam * (fixedLoadMask B m0 m1 m2 x b c uMask * S) ≤
          sumFin lam * (countMask B uMask * A) * k := by
        have h2 := Nat.mul_le_mul_right k hsum
        rw [hsplit] at h2
        omega
      rw [Nat.mul_add, ← hr]
      exact h1
    exact Nat.le_of_mul_le_mul_left hmul hQpos
  have hQ0 : g.Q0.length ≤ capMask cap m0 := by
    rw [hq0eq]
    exact hlift _ (fun v => S - (cornerB b0 b1 v + cornerC c0 c1 v)) m0 hCq0 (fun v => (hcorner v).2.1)
  have hQ1 : g.Q1.length ≤ capMask cap m1 := by
    rw [hq1eq]
    exact hlift _ (fun v => S - (cornerX x0 x1 v + cornerC c0 c1 v)) m1 hCq1 (fun v => (hcorner v).2.2.1)
  have hQ2 : g.Q2.length ≤ capMask cap m2 := by
    rw [hq2eq]
    exact hlift _ (fun v => S - (cornerX x0 x1 v + cornerB b0 b1 v)) m2 hCq2 (fun v => (hcorner v).2.2.2.1)
  have hQ01 : g.Q0.length + g.Q1.length ≤ capMask cap (m0 ||| m1) := by
    rw [hq0eq, hq1eq]
    apply hlift _ (fun v => (S - (cornerB b0 b1 v + cornerC c0 c1 v)) +
        (S - (cornerX x0 x1 v + cornerC c0 c1 v))) (m0 ||| m1)
    · simp only [Nat.add_mul, Nat.mul_add, sumFin_add]
      exact Nat.add_le_add hCq0 hCq1
    · intro v; exact (hcorner v).2.2.2.2.1
  have hQ02 : g.Q0.length + g.Q2.length ≤ capMask cap (m0 ||| m2) := by
    rw [hq0eq, hq2eq]
    apply hlift _ (fun v => (S - (cornerB b0 b1 v + cornerC c0 c1 v)) +
        (S - (cornerX x0 x1 v + cornerB b0 b1 v))) (m0 ||| m2)
    · simp only [Nat.add_mul, Nat.mul_add, sumFin_add]
      exact Nat.add_le_add hCq0 hCq2
    · intro v; exact (hcorner v).2.2.2.2.2.1
  have hQ12 : g.Q1.length + g.Q2.length ≤ capMask cap (m1 ||| m2) := by
    rw [hq1eq, hq2eq]
    apply hlift _ (fun v => (S - (cornerX x0 x1 v + cornerC c0 c1 v)) +
        (S - (cornerX x0 x1 v + cornerB b0 b1 v))) (m1 ||| m2)
    · simp only [Nat.add_mul, Nat.mul_add, sumFin_add]
      exact Nat.add_le_add hCq1 hCq2
    · intro v; exact (hcorner v).2.2.2.2.2.2.1
  have hQ012 : g.Q0.length + g.Q1.length + g.Q2.length ≤ capMask cap (m0 ||| m1 ||| m2) := by
    rw [hq0eq, hq1eq, hq2eq]
    apply hlift _ (fun v => (S - (cornerB b0 b1 v + cornerC c0 c1 v)) +
        (S - (cornerX x0 x1 v + cornerC c0 c1 v)) +
        (S - (cornerX x0 x1 v + cornerB b0 b1 v))) (m0 ||| m1 ||| m2)
    · simp only [Nat.add_mul, Nat.mul_add, sumFin_add]
      exact Nat.add_le_add (Nat.add_le_add hCq0 hCq1) hCq2
    · intro v; exact (hcorner v).2.2.2.2.2.2.2
  obtain ⟨flow0, flow1, flow2, hf0b, hf1b, hf2b, hf0s, hf1s, hf2s, hfle⟩ :=
    hall_flow_3 g.Q0.length g.Q1.length g.Q2.length m0 m1 m2 cap hQ0 hQ1 hQ2 hQ01 hQ02 hQ12 hQ012
  let caps0 := finList flow0
  let caps1 := finList flow1
  let caps2 := finList flow2
  have hsum_finList : ∀ {N : Nat} (fv : Fin N → Nat), (finList fv).sum = sumFin fv := by
    intro N fv
    induction N with
    | zero => rfl
    | succ n ih => simp [finList, sumFin, ih]
  have hget_finList : ∀ {N : Nat} (fv : Fin N → Nat) (j : Fin N),
      (finList fv)[j.val]'(by rw [finList_length]; exact j.isLt) = fv j := by
    intro N fv j
    induction N with
    | zero => exact Fin.elim0 j
    | succ n ih =>
      cases j using Fin.cases with
      | zero => simp [finList]
      | succ j' => simpa [finList] using ih (fun i => fv i.succ) j'
  let ch0 := chunkList g.Q0 caps0
  let ch1 := chunkList g.Q1 caps1
  let ch2 := chunkList g.Q2 caps2
  have hch0_len : ch0.length = B := by simp [ch0, chunkList_length, caps0, finList_length]
  have hch1_len : ch1.length = B := by simp [ch1, chunkList_length, caps1, finList_length]
  have hch2_len : ch2.length = B := by simp [ch2, chunkList_length, caps2, finList_length]
  let binOf : Fin B → List α := fun j =>
    unionAll [
      if hasBit m0 j.val then g.P0 else [],
      if hasBit m1 j.val then g.P1 else [],
      if hasBit m2 j.val then g.P2 else [],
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
    · split; exact g.P0_nodup hu; simp
    · split; exact g.P1_nodup hu; simp
    · split; exact g.P2_nodup hu; simp
    · exact chunkList_nodup (g.Q0_nodup hu) caps0 _ (List.getElem_mem _)
    · exact chunkList_nodup (g.Q1_nodup hu) caps1 _ (List.getElem_mem _)
    · exact chunkList_nodup (g.Q2_nodup hu) caps2 _ (List.getElem_mem _)
  have hbin_len : ∀ j, (binOf j).length ≤ M := by
    intro j
    have hle := length_unionAll_le [
      if hasBit m0 j.val then g.P0 else [],
      if hasBit m1 j.val then g.P1 else [],
      if hasBit m2 j.val then g.P2 else [],
      ch0[j.val]'(by rw [hch0_len]; exact j.isLt),
      ch1[j.val]'(by rw [hch1_len]; exact j.isLt),
      ch2[j.val]'(by rw [hch2_len]; exact j.isLt)
    ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hle
    have hc0 := chunkList_get_length_le g.Q0 caps0 j.val (by simp [caps0, finList_length, j.isLt])
    have hc1 := chunkList_get_length_le g.Q1 caps1 j.val (by simp [caps1, finList_length, j.isLt])
    have hc2 := chunkList_get_length_le g.Q2 caps2 j.val (by simp [caps2, finList_length, j.isLt])
    rw [hget_finList flow0 j] at hc0
    rw [hget_finList flow1 j] at hc1
    rw [hget_finList flow2 j] at hc2
    have hfl := hfle j
    have hfj := hf_le j
    have hp0 : (if hasBit m0 j.val then g.P0 else []).length = if hasBit m0 j.val then x else 0 := by
      cases hasBit m0 j.val <;> simp [x]
    have hp1 : (if hasBit m1 j.val then g.P1 else []).length = if hasBit m1 j.val then b else 0 := by
      cases hasBit m1 j.val <;> simp [b]
    have hp2 : (if hasBit m2 j.val then g.P2 else []).length = if hasBit m2 j.val then c else 0 := by
      cases hasBit m2 j.val <;> simp [c]
    dsimp only [cap, f, fixedLoadAt] at hfl hfj
    have hbin_eq : (binOf j).length ≤ (if hasBit m0 j.val then x else 0) +
        (if hasBit m1 j.val then b else 0) + (if hasBit m2 j.val then c else 0) +
        flow0 j + flow1 j + flow2 j := by
      have hc0' : (ch0[j.val]'(by rw [hch0_len]; exact j.isLt)).length ≤ flow0 j := hc0
      have hc1' : (ch1[j.val]'(by rw [hch1_len]; exact j.isLt)).length ≤ flow1 j := hc1
      have hc2' : (ch2[j.val]'(by rw [hch2_len]; exact j.isLt)).length ≤ flow2 j := hc2
      rw [hp0, hp1, hp2] at hle
      exact Nat.le_trans hle (by omega)
    omega
  obtain ⟨E, hEH, hEmiss⟩ := avoid_fin_family havoid binOf hbin_nd hbin_len
  obtain ⟨u, v, huv⟩ := hprop (mkTuple3 g.A1 g.A2 g.A3 E) (mkTuple3_H g.h1 g.h2 g.h3 hEH)
  have hu1 : u ∈ g.A1 ∨ v ∈ g.A1 := by simpa [mkTuple3_eval_A1] using huv ⟨B, by omega⟩
  have hu2 : u ∈ g.A2 ∨ v ∈ g.A2 := by simpa [mkTuple3_eval_A2] using huv ⟨B + 1, by omega⟩
  have hu3 : u ∈ g.A3 ∨ v ∈ g.A3 := by simpa [mkTuple3_eval_A3] using huv ⟨B + 2, by omega⟩
  have hEhit : ∀ j : Fin B, u ∈ E j ∨ v ∈ E j := fun j => by
    simpa [mkTuple3_eval_bin] using huv ⟨j.val, by omega⟩
  have hkill_bin : ∀ (j : Fin B), u ∈ binOf j → v ∈ binOf j → False := by
    intro j huB hvB
    rcases hEhit j with huE | hvE
    · exact hEmiss j u huB huE
    · exact hEmiss j v hvB hvE
  have hP0_in : ∀ (j : Fin B) (z : α), hasBit m0 j.val = true → z ∈ g.P0 → z ∈ binOf j := by
    intro j z hb hz
    exact mem_unionAll.mpr ⟨if hasBit m0 j.val then g.P0 else [], by simp, by simp [hb, hz]⟩
  have hP1_in : ∀ (j : Fin B) (z : α), hasBit m1 j.val = true → z ∈ g.P1 → z ∈ binOf j := by
    intro j z hb hz
    exact mem_unionAll.mpr ⟨if hasBit m1 j.val then g.P1 else [], by simp, by simp [hb, hz]⟩
  have hP2_in : ∀ (j : Fin B) (z : α), hasBit m2 j.val = true → z ∈ g.P2 → z ∈ binOf j := by
    intro j z hb hz
    exact mem_unionAll.mpr ⟨if hasBit m2 j.val then g.P2 else [], by simp, by simp [hb, hz]⟩
  have hQ0_in : ∀ z : α, z ∈ g.Q0 → ∃ j : Fin B, hasBit m0 j.val = true ∧ z ∈ binOf j := by
    intro z hz
    obtain ⟨idx, hidx, hmem⟩ := chunkList_cover caps0 (by rw [hsum_finList, hf0s]; exact Nat.le_refl _) hz
    have hidxB : idx < B := by simpa [caps0, finList_length] using hidx
    let j : Fin B := ⟨idx, hidxB⟩
    have hbit : hasBit m0 j.val = true := by
      cases hb : hasBit m0 j.val
      · have hz0 := hf0b j hb
        have hlen := chunkList_get_length_le g.Q0 caps0 idx hidx
        rw [hget_finList flow0 j, hz0] at hlen
        cases hch : ch0[idx]'(by rw [hch0_len]; exact hidxB) with
        | nil => simp [ch0, hch] at hmem
        | cons _ _ => simp [ch0, hch] at hlen
      · rfl
    exact ⟨j, hbit, mem_unionAll.mpr ⟨ch0[j.val]'(by rw [hch0_len]; exact j.isLt), by simp, hmem⟩⟩
  have hQ1_in : ∀ z : α, z ∈ g.Q1 → ∃ j : Fin B, hasBit m1 j.val = true ∧ z ∈ binOf j := by
    intro z hz
    obtain ⟨idx, hidx, hmem⟩ := chunkList_cover caps1 (by rw [hsum_finList, hf1s]; exact Nat.le_refl _) hz
    have hidxB : idx < B := by simpa [caps1, finList_length] using hidx
    let j : Fin B := ⟨idx, hidxB⟩
    have hbit : hasBit m1 j.val = true := by
      cases hb : hasBit m1 j.val
      · have hz0 := hf1b j hb
        have hlen := chunkList_get_length_le g.Q1 caps1 idx hidx
        rw [hget_finList flow1 j, hz0] at hlen
        cases hch : ch1[idx]'(by rw [hch1_len]; exact hidxB) with
        | nil => simp [ch1, hch] at hmem
        | cons _ _ => simp [ch1, hch] at hlen
      · rfl
    exact ⟨j, hbit, mem_unionAll.mpr ⟨ch1[j.val]'(by rw [hch1_len]; exact j.isLt), by simp, hmem⟩⟩
  have hQ2_in : ∀ z : α, z ∈ g.Q2 → ∃ j : Fin B, hasBit m2 j.val = true ∧ z ∈ binOf j := by
    intro z hz
    obtain ⟨idx, hidx, hmem⟩ := chunkList_cover caps2 (by rw [hsum_finList, hf2s]; exact Nat.le_refl _) hz
    have hidxB : idx < B := by simpa [caps2, finList_length] using hidx
    let j : Fin B := ⟨idx, hidxB⟩
    have hbit : hasBit m2 j.val = true := by
      cases hb : hasBit m2 j.val
      · have hz0 := hf2b j hb
        have hlen := chunkList_get_length_le g.Q2 caps2 idx hidx
        rw [hget_finList flow2 j, hz0] at hlen
        cases hch : ch2[idx]'(by rw [hch2_len]; exact hidxB) with
        | nil => simp [ch2, hch] at hmem
        | cons _ _ => simp [ch2, hch] at hlen
      · rfl
    exact ⟨j, hbit, mem_unionAll.mpr ⟨ch2[j.val]'(by rw [hch2_len]; exact j.isLt), by simp, hmem⟩⟩
  obtain ⟨j01, hj01_0, hj01_1⟩ := exists_bit_of_and_pos hm0lt h01
  obtain ⟨j02, hj02_0, hj02_2⟩ := exists_bit_of_and_pos hm0lt h02
  obtain ⟨j12, hj12_1, hj12_2⟩ := exists_bit_of_and_pos hm1lt h12
  rcases g.classify_2transversal hu1 hu2 hu3 with
    ⟨huP0, hvP1 | hvP2 | hvQ0⟩ | ⟨hvP0, huP1 | huP2 | huQ0⟩ |
    ⟨huP1, hvP2 | hvQ1⟩ | ⟨hvP1, huP2 | huQ1⟩ |
    ⟨huP2, hvQ2⟩ | ⟨hvP2, huQ2⟩
  · exact hkill_bin j01 (hP0_in j01 u hj01_0 huP0) (hP1_in j01 v hj01_1 hvP1)
  · exact hkill_bin j02 (hP0_in j02 u hj02_0 huP0) (hP2_in j02 v hj02_2 hvP2)
  · obtain ⟨j, hj, hvB⟩ := hQ0_in v hvQ0
    exact hkill_bin j (hP0_in j u hj huP0) hvB
  · exact hkill_bin j01 (hP1_in j01 u hj01_1 huP1) (hP0_in j01 v hj01_0 hvP0)
  · exact hkill_bin j02 (hP2_in j02 u hj02_2 huP2) (hP0_in j02 v hj02_0 hvP0)
  · obtain ⟨j, hj, huB⟩ := hQ0_in u huQ0
    exact hkill_bin j huB (hP0_in j v hj hvP0)
  · exact hkill_bin j12 (hP1_in j12 u hj12_1 huP1) (hP2_in j12 v hj12_2 hvP2)
  · obtain ⟨j, hj, hvB⟩ := hQ1_in v hvQ1
    exact hkill_bin j (hP1_in j u hj huP1) hvB
  · exact hkill_bin j12 (hP2_in j12 u hj12_2 huP2) (hP1_in j12 v hj12_1 hvP1)
  · obtain ⟨j, hj, huB⟩ := hQ1_in u huQ1
    exact hkill_bin j huB (hP1_in j v hj hvP1)
  · obtain ⟨j, hj, hvB⟩ := hQ2_in v hvQ2
    exact hkill_bin j (hP2_in j u hj huP2) hvB
  · obtain ⟨j, hj, huB⟩ := hQ2_in u huQ2
    exact hkill_bin j huB (hP2_in j v hj hvP2)

/-! ### 2. Multi-Mask 4-Bin Direct Primal 8-Corner Static Templates (for `r = 7`) -/

structure MultiTmpl where
  m0 : List Nat
  m1 : List Nat
  m2 : List Nat
  m3 : List Nat
  m4 : List Nat
  m5 : List Nat

def MultiTmpl.atom (T : MultiTmpl) (a : Fin 6) : List Nat :=
  match a.val with
  | 0 => T.m0
  | 1 => T.m1
  | 2 => T.m2
  | 3 => T.m3
  | 4 => T.m4
  | _ => T.m5

def allInter (l1 l2 : List Nat) : Bool :=
  l1.all (fun x => l2.all (fun y => decide ((x &&& y) ≠ 0)))

def binCountList (l : List Nat) (b : Nat) : Nat :=
  (l.map (fun m => if hasBit m b then 1 else 0)).sum

def validMultiTmpl (T : MultiTmpl) : Bool :=
  T.m0.all (fun m => decide (m > 0) && decide (m < 16)) &&
  T.m1.all (fun m => decide (m > 0) && decide (m < 16)) &&
  T.m2.all (fun m => decide (m > 0) && decide (m < 16)) &&
  T.m3.all (fun m => decide (m > 0) && decide (m < 16)) &&
  T.m4.all (fun m => decide (m > 0) && decide (m < 16)) &&
  T.m5.all (fun m => decide (m > 0) && decide (m < 16)) &&
  allInter T.m0 T.m1 && allInter T.m0 T.m2 && allInter T.m1 T.m2 &&
  allInter T.m0 T.m3 && allInter T.m1 T.m4 && allInter T.m2 T.m5 &&
  (List.range 4).all (fun b =>
    decide (binCountList T.m0 b + binCountList T.m1 b + binCountList T.m2 b +
            binCountList T.m3 b + binCountList T.m4 b + binCountList T.m5 b ≤ 9))

def binLoadList : List Nat → List Nat → Nat → Nat
  | [], _, _ => 0
  | _, [], _ => 0
  | m :: ms, w :: ws, b => (if hasBit m b then w else 0) + binLoadList ms ws b

abbrev CornerWeights := List (List Nat)

def getAtomW (cw : CornerWeights) (a : Nat) : List Nat :=
  cw.getD a []

def checkMultiMaskCorner (T : MultiTmpl) (cw : CornerWeights) (xv bv cv S A : Nat) : Bool :=
  decide (cw.length = 6) &&
  decide ((getAtomW cw 0).length = T.m0.length) &&
  decide ((getAtomW cw 1).length = T.m1.length) &&
  decide ((getAtomW cw 2).length = T.m2.length) &&
  decide ((getAtomW cw 3).length = T.m3.length) &&
  decide ((getAtomW cw 4).length = T.m4.length) &&
  decide ((getAtomW cw 5).length = T.m5.length) &&
  decide (xv ≤ (getAtomW cw 0).sum) &&
  decide (bv ≤ (getAtomW cw 1).sum) &&
  decide (cv ≤ (getAtomW cw 2).sum) &&
  decide (S - (bv + cv) ≤ (getAtomW cw 3).sum) &&
  decide (S - (xv + cv) ≤ (getAtomW cw 4).sum) &&
  decide (S - (xv + bv) ≤ (getAtomW cw 5).sum) &&
  (List.range 4).all (fun b =>
    decide (binLoadList T.m0 (getAtomW cw 0) b +
            binLoadList T.m1 (getAtomW cw 1) b +
            binLoadList T.m2 (getAtomW cw 2) b +
            binLoadList T.m3 (getAtomW cw 3) b +
            binLoadList T.m4 (getAtomW cw 4) b +
            binLoadList T.m5 (getAtomW cw 5) b ≤ A))

def checkMultiMaskBox (T : MultiTmpl) (w8 : List CornerWeights) (x0 x1 b0 b1 c0 c1 S A : Nat) : Bool :=
  validMultiTmpl T &&
  decide (w8.length = 8) &&
  (List.range 8).all (fun vi =>
    let xv := if vi / 4 == 0 then x0 else x1
    let bv := if (vi / 2) % 2 == 0 then b0 else b1
    let cv := if vi % 2 == 0 then c0 else c1
    checkMultiMaskCorner T (w8.getD vi []) xv bv cv S A)

private theorem allInter_spec {l1 l2 : List Nat} (h : allInter l1 l2 = true)
    {x y : Nat} (hx : x ∈ l1) (hy : y ∈ l2) : (x &&& y) ≠ 0 := by
  simp only [allInter, List.all_eq_true, decide_eq_true_eq] at h
  exact h x hx y hy

private def combineWeights (lam : Fin 8 → Nat) (ws : Fin 8 → List Nat) (len : Nat) : List Nat :=
  (List.range len).map (fun i => sumFin (fun v => lam v * (ws v).getD i 0))

private theorem combineWeights_length (lam : Fin 8 → Nat) (ws : Fin 8 → List Nat) (len : Nat) :
    (combineWeights lam ws len).length = len := by
  simp [combineWeights]

private theorem sum_range_getD {l : List Nat} {len : Nat} (hl : l.length = len) :
    ((List.range len).map (fun i => l.getD i 0)).sum = l.sum := by
  subst hl
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.sum_cons, List.getD_cons_zero]
    have heq : (List.range t.length).map ((fun i => (a :: t).getD i 0) ∘ Nat.succ) =
        (List.range t.length).map (fun i => t.getD i 0) := by
      apply List.map_congr_left
      intro i _
      simp [List.getD_cons_succ]
    rw [heq, ih]

private theorem combineWeights_sum (lam : Fin 8 → Nat) (ws : Fin 8 → List Nat) (len : Nat)
    (hlen : ∀ v, (ws v).length = len) :
    (combineWeights lam ws len).sum = sumFin (fun v => lam v * (ws v).sum) := by
  have hswap : ∀ (n : Nat) (F : Nat → Fin 8 → Nat),
      ((List.range n).map (fun i => sumFin (fun v => F i v))).sum =
      sumFin (fun v => ((List.range n).map (fun i => F i v)).sum) := by
    intro n F
    induction n with
    | zero => simp [sumFin_zero]
    | succ m ih =>
      simp only [List.range_succ, List.map_append, List.map_singleton, list_sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero, ih, sumFin_add]
  simp only [combineWeights]
  rw [hswap]
  apply sumFin_congr
  intro v
  have hmul : ((List.range len).map (fun i => lam v * (ws v).getD i 0)).sum =
      lam v * ((List.range len).map (fun i => (ws v).getD i 0)).sum := by
    clear hswap hlen
    induction len with
    | zero => simp
    | succ m ih =>
      simp only [List.range_succ, List.map_append, List.map_singleton, list_sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero, ih, Nat.mul_add]
  rw [hmul, sum_range_getD (hlen v)]

private theorem binLoadList_eq_range (ms ws : List Nat) (b : Nat) (hl : ws.length = ms.length) :
    binLoadList ms ws b =
      ((List.range ms.length).map (fun i => if hasBit (ms.getD i 0) b then ws.getD i 0 else 0)).sum := by
  induction ms generalizing ws with
  | nil => simp [binLoadList]
  | cons m mt ih =>
    cases ws with
    | nil => simp at hl
    | cons w wt =>
      simp only [List.length_cons] at hl
      have hlt : wt.length = mt.length := by omega
      simp only [binLoadList, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.map_map, List.sum_cons, List.getD_cons_zero]
      congr 1
      have heq : (List.range mt.length).map
          ((fun i => if hasBit ((m :: mt).getD i 0) b then (w :: wt).getD i 0 else 0) ∘ Nat.succ) =
          (List.range mt.length).map (fun i => if hasBit (mt.getD i 0) b then wt.getD i 0 else 0) := by
        apply List.map_congr_left
        intro i _
        simp [List.getD_cons_succ]
      rw [heq, ih wt hlt]

private theorem binLoadList_combine (lam : Fin 8 → Nat) (ms : List Nat)
    (ws : Fin 8 → List Nat) (b : Nat) (hlen : ∀ v, (ws v).length = ms.length) :
    binLoadList ms (combineWeights lam ws ms.length) b =
      sumFin (fun v => lam v * binLoadList ms (ws v) b) := by
  rw [binLoadList_eq_range ms _ b (combineWeights_length _ _ _)]
  have hswap : ∀ (n : Nat) (F : Nat → Fin 8 → Nat),
      ((List.range n).map (fun i => sumFin (fun v => F i v))).sum =
      sumFin (fun v => ((List.range n).map (fun i => F i v)).sum) := by
    intro n F
    induction n with
    | zero => simp [sumFin_zero]
    | succ m ih =>
      simp only [List.range_succ, List.map_append, List.map_singleton, list_sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero, ih, sumFin_add]
  have h1 : (List.range ms.length).map
      (fun i => if hasBit (ms.getD i 0) b then (combineWeights lam ws ms.length).getD i 0 else 0) =
      (List.range ms.length).map
      (fun i => sumFin (fun v => lam v * (if hasBit (ms.getD i 0) b then (ws v).getD i 0 else 0))) := by
    apply List.map_congr_left
    intro i hi
    have hilt : i < ms.length := List.mem_range.mp hi
    have hget : (combineWeights lam ws ms.length).getD i 0 = sumFin (fun v => lam v * (ws v).getD i 0) := by
      simp only [combineWeights, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hilt]
      rfl
    rw [hget]
    cases hasBit (ms.getD i 0) b <;> simp [sumFin_zero]
  rw [h1, hswap]
  apply sumFin_congr
  intro v
  rw [binLoadList_eq_range ms (ws v) b (hlen v)]
  clear hswap h1 hlen
  induction ms.length with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, list_sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero, ih, Nat.mul_add]

private theorem binLoadList_caps (ms W : List Nat) (k D b : Nat) (hD : D > 0)
    (hlen : W.length = ms.length) :
    binLoadList ms (W.map (fun w => (w * k) / D + 1)) b ≤
      (binLoadList ms W b * k) / D + binCountList ms b := by
  have hsplit : ∀ (mL wL : List Nat), wL.length = mL.length →
      binLoadList mL (wL.map (fun w => (w * k) / D + 1)) b =
      binLoadList mL (wL.map (fun w => (w * k) / D)) b + binCountList mL b := by
    intro mL wL hl
    induction mL generalizing wL with
    | nil => simp [binLoadList, binCountList]
    | cons m mt ih =>
      cases wL with
      | nil => simp at hl
      | cons w wt =>
        simp only [List.length_cons] at hl
        simp only [List.map_cons, binLoadList]
        rw [ih wt (by omega)]
        simp only [binCountList, List.map_cons, List.sum_cons]
        cases hasBit m b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  rw [hsplit ms W hlen]
  have hdiv : binLoadList ms (W.map (fun w => (w * k) / D)) b ≤ (binLoadList ms W b * k) / D := by
    induction ms generalizing W with
    | nil => simp [binLoadList]
    | cons m mt ih =>
      cases W with
      | nil => simp at hlen
      | cons w wt =>
        simp only [List.length_cons] at hlen
        simp only [List.map_cons, binLoadList]
        have ihr := ih wt (by omega)
        cases hasBit m b
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ihr
        · simp only [↓reduceIte, Nat.add_mul]
          have hadd : (w * k) / D + (binLoadList mt wt b * k) / D ≤
              (w * k + binLoadList mt wt b * k) / D := by
            have h1 := sum_div_le_div_sum hD [w * k, binLoadList mt wt b * k]
            simpa using h1
          omega
  omega

private def selectBinChunks {α : Type} : List Nat → List (List α) → Nat → List (List α)
  | [], _, _ => []
  | _, [], _ => []
  | m :: ms, ch :: chs, b =>
    if hasBit m b then ch :: selectBinChunks ms chs b else selectBinChunks ms chs b

private theorem selectBinChunks_nodup {α : Type} (ms : List Nat) (chs : List (List α)) (b : Nat)
    (hnd : ∀ c, c ∈ chs → c.Nodup) :
    ∀ c, c ∈ selectBinChunks ms chs b → c.Nodup := by
  induction ms generalizing chs with
  | nil => simp [selectBinChunks]
  | cons m mt ih =>
    cases chs with
    | nil => simp [selectBinChunks]
    | cons c ct =>
      intro x hx
      simp only [selectBinChunks] at hx
      split at hx
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hnd x (by simp)
        · exact ih ct (fun y hy => hnd y (by simp [hy])) x hx
      · exact ih ct (fun y hy => hnd y (by simp [hy])) x hx

private theorem selectBinChunks_len_le {α : Type} (A : List α) (ms caps : List Nat) (b : Nat)
    (hlen : caps.length = ms.length) :
    ((selectBinChunks ms (chunkList A caps) b).map List.length).sum ≤ binLoadList ms caps b := by
  induction ms generalizing A caps with
  | nil => simp [selectBinChunks, binLoadList]
  | cons m mt ih =>
    cases caps with
    | nil => simp at hlen
    | cons c ct =>
      simp only [List.length_cons] at hlen
      simp only [chunkList, selectBinChunks, binLoadList]
      have ihr := ih (A.drop c) ct (by omega)
      cases hasBit m b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ihr
      · simp only [↓reduceIte, List.map_cons, List.sum_cons, List.length_take]
        have hmin : min c A.length ≤ c := Nat.min_le_left c A.length
        omega

private theorem selectBinChunks_mem {α : Type} (ms : List Nat) (chs : List (List α)) (b : Nat)
    (hlen : chs.length = ms.length) {i : Nat} (hi : i < ms.length)
    (hbit : hasBit (ms[i]'hi) b = true) :
    (chs[i]'(by rw [hlen]; exact hi)) ∈ selectBinChunks ms chs b := by
  induction ms generalizing chs i with
  | nil => cases hi
  | cons m mt ih =>
    cases chs with
    | nil => simp at hlen
    | cons c ct =>
      simp only [List.length_cons] at hlen
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hbit ⊢
        simp [selectBinChunks, hbit]
      | succ j =>
        simp only [List.getElem_cons_succ] at hbit ⊢
        have hmem := ih ct (by omega) (Nat.lt_of_succ_lt_succ hi) hbit
        simp only [selectBinChunks]
        split
        · exact List.mem_cons_of_mem c hmem
        · exact hmem

private theorem sum_caps_ge {A_len : Nat} (W : List Nat) (k D : Nat) (hD : D > 0)
    (hge : A_len * D ≤ W.sum * k) :
    A_len ≤ (W.map (fun w => (w * k) / D + 1)).sum := by
  cases W with
  | nil =>
    simp only [List.sum_nil, Nat.zero_mul] at hge
    have hz : A_len = 0 := by
      cases A_len with
      | zero => rfl
      | succ m =>
        have : (m + 1) * D > 0 := Nat.mul_pos (Nat.zero_lt_succ m) hD
        omega
    simp [hz]
  | cons w wt =>
    have hstrict : (w :: wt).sum * k < ((w :: wt).map (fun x => (x * k) / D + 1)).sum * D := by
      clear hge
      induction wt generalizing w with
      | nil =>
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero, List.map_cons, List.map_nil]
        have hd := Nat.div_add_mod (w * k) D
        have hm := Nat.mod_lt (w * k) hD
        have h1 : ((w * k) / D + 1) * D = D * ((w * k) / D) + D := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      | cons w2 wt2 ih =>
        have hrec := ih w2
        have hw : w * k < ((w * k) / D + 1) * D := by
          have hd := Nat.div_add_mod (w * k) D
          have hm := Nat.mod_lt (w * k) hD
          have h1 : ((w * k) / D + 1) * D = D * ((w * k) / D) + D := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
          omega
        simp only [List.sum_cons, List.map_cons, Nat.add_mul] at hrec hw ⊢
        exact Nat.add_lt_add hw hrec
    have hlt : A_len * D < ((w :: wt).map (fun x => (x * k) / D + 1)).sum * D :=
      Nat.lt_of_le_of_lt hge hstrict
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hlt)

theorem multi_mask_primal_contradiction {α : Type} [DecidableEq α]
    {H : List α → Prop} {k S A x0 x1 b0 b1 c0 c1 : Nat}
    (T : MultiTmpl) (w8 : List CornerWeights)
    (hS : S > 0)
    (hu : IsKUniform H k) (hprop : HasProp2 H 7)
    (havoid : Avoidable H (A * k / S + 9))
    (g : GoodTriple H k)
    (hx0 : x0 * k ≤ g.P0.length * S) (hx1 : g.P0.length * S ≤ x1 * k)
    (hb0 : b0 * k ≤ g.P1.length * S) (hb1 : g.P1.length * S ≤ b1 * k)
    (hc0 : c0 * k ≤ g.P2.length * S) (hc1 : g.P2.length * S ≤ c1 * k)
    (hcheck : checkMultiMaskBox T w8 x0 x1 b0 b1 c0 c1 S A = true) : False := by
  simp only [checkMultiMaskBox, Bool.and_eq_true, decide_eq_true_eq, all_range_iff] at hcheck
  rcases hcheck with ⟨⟨hvalid, _⟩, hcorners⟩
  simp only [validMultiTmpl, Bool.and_eq_true, decide_eq_true_eq, all_range_iff] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm0b, hm1b⟩, hm2b⟩, hm3b⟩, hm4b⟩, hm5b⟩, hi01⟩, hi02⟩, hi12⟩, hi03⟩, hi14⟩, hi25⟩, hcnt9⟩
  have hlt0 : ∀ m ∈ T.m0, m < 16 := fun m hm => by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm0b; exact (hm0b m hm).2
  have hlt1 : ∀ m ∈ T.m1, m < 16 := fun m hm => by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm1b; exact (hm1b m hm).2
  have hlt2 : ∀ m ∈ T.m2, m < 16 := fun m hm => by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm2b; exact (hm2b m hm).2
  have hlt3 : ∀ m ∈ T.m3, m < 16 := fun m hm => by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm3b; exact (hm3b m hm).2
  have hlt4 : ∀ m ∈ T.m4, m < 16 := fun m hm => by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm4b; exact (hm4b m hm).2
  have hlt5 : ∀ m ∈ T.m5, m < 16 := fun m hm => by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm5b; exact (hm5b m hm).2
  let x := g.P0.length
  let b := g.P1.length
  let c := g.P2.length
  have hq0eq : g.Q0.length = k - (b + c) := by have := g.len_P1_add_P2_add_Q0 hu; omega
  have hq1eq : g.Q1.length = k - (x + c) := by have := g.len_P0_add_P2_add_Q1 hu; omega
  have hq2eq : g.Q2.length = k - (x + b) := by have := g.len_P0_add_P1_add_Q2 hu; omega
  obtain ⟨lam, hQpos, hEx, hEb, hEc, hCq0, hCq1, hCq2⟩ :=
    trilinear_8corner hx0 hx1 hb0 hb1 hc0 hc1
  let Q := sumFin lam
  let D := Q * S
  have hDpos : D > 0 := Nat.mul_pos hQpos hS
  let cwOf : Fin 8 → CornerWeights := fun v => w8.getD v.val []
  have hcw : ∀ v : Fin 8,
      (getAtomW (cwOf v) 0).length = T.m0.length ∧
      (getAtomW (cwOf v) 1).length = T.m1.length ∧
      (getAtomW (cwOf v) 2).length = T.m2.length ∧
      (getAtomW (cwOf v) 3).length = T.m3.length ∧
      (getAtomW (cwOf v) 4).length = T.m4.length ∧
      (getAtomW (cwOf v) 5).length = T.m5.length ∧
      cornerX x0 x1 v ≤ (getAtomW (cwOf v) 0).sum ∧
      cornerB b0 b1 v ≤ (getAtomW (cwOf v) 1).sum ∧
      cornerC c0 c1 v ≤ (getAtomW (cwOf v) 2).sum ∧
      S - (cornerB b0 b1 v + cornerC c0 c1 v) ≤ (getAtomW (cwOf v) 3).sum ∧
      S - (cornerX x0 x1 v + cornerC c0 c1 v) ≤ (getAtomW (cwOf v) 4).sum ∧
      S - (cornerX x0 x1 v + cornerB b0 b1 v) ≤ (getAtomW (cwOf v) 5).sum ∧
      ∀ bin : Fin 4,
        binLoadList T.m0 (getAtomW (cwOf v) 0) bin.val +
        binLoadList T.m1 (getAtomW (cwOf v) 1) bin.val +
        binLoadList T.m2 (getAtomW (cwOf v) 2) bin.val +
        binLoadList T.m3 (getAtomW (cwOf v) 3) bin.val +
        binLoadList T.m4 (getAtomW (cwOf v) 4) bin.val +
        binLoadList T.m5 (getAtomW (cwOf v) 5) bin.val ≤ A := by
    intro v
    have hv := hcorners v
    simp only [checkMultiMaskCorner, Bool.and_eq_true, decide_eq_true_eq, all_range_iff] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hl0⟩, hl1⟩, hl2⟩, hl3⟩, hl4⟩, hl5⟩, hs0⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hbl⟩
    exact ⟨hl0, hl1, hl2, hl3, hl4, hl5, hs0, hs1, hs2, hs3, hs4, hs5, hbl⟩
  let W0 := combineWeights lam (fun v => getAtomW (cwOf v) 0) T.m0.length
  let W1 := combineWeights lam (fun v => getAtomW (cwOf v) 1) T.m1.length
  let W2 := combineWeights lam (fun v => getAtomW (cwOf v) 2) T.m2.length
  let W3 := combineWeights lam (fun v => getAtomW (cwOf v) 3) T.m3.length
  let W4 := combineWeights lam (fun v => getAtomW (cwOf v) 4) T.m4.length
  let W5 := combineWeights lam (fun v => getAtomW (cwOf v) 5) T.m5.length
  let U0 := W0.map (fun w => (w * k) / D + 1)
  let U1 := W1.map (fun w => (w * k) / D + 1)
  let U2 := W2.map (fun w => (w * k) / D + 1)
  let U3 := W3.map (fun w => (w * k) / D + 1)
  let U4 := W4.map (fun w => (w * k) / D + 1)
  let U5 := W5.map (fun w => (w * k) / D + 1)
  have hcov0 : g.P0.length ≤ U0.sum := by
    apply sum_caps_ge W0 k D hDpos
    have h1 : x * D = sumFin (fun v => lam v * cornerX x0 x1 v) * k := by
      simp only [D, Q, Nat.mul_left_comm x (sumFin lam) S]; exact hEx.symm
    have h2 : sumFin (fun v => lam v * cornerX x0 x1 v) ≤ W0.sum := by
      rw [combineWeights_sum lam _ _ (fun v => (hcw v).1)]
      exact sumFin_le (fun v => Nat.mul_le_mul_left (lam v) (hcw v).2.2.2.2.2.2.1)
    have h3 := Nat.mul_le_mul_right k h2
    dsimp only [x] at h1; omega
  have hcov1 : g.P1.length ≤ U1.sum := by
    apply sum_caps_ge W1 k D hDpos
    have h1 : b * D = sumFin (fun v => lam v * cornerB b0 b1 v) * k := by
      simp only [D, Q, Nat.mul_left_comm b (sumFin lam) S]; exact hEb.symm
    have h2 : sumFin (fun v => lam v * cornerB b0 b1 v) ≤ W1.sum := by
      rw [combineWeights_sum lam _ _ (fun v => (hcw v).2.1)]
      exact sumFin_le (fun v => Nat.mul_le_mul_left (lam v) (hcw v).2.2.2.2.2.2.2.1)
    have h3 := Nat.mul_le_mul_right k h2
    dsimp only [b] at h1; omega
  have hcov2 : g.P2.length ≤ U2.sum := by
    apply sum_caps_ge W2 k D hDpos
    have h1 : c * D = sumFin (fun v => lam v * cornerC c0 c1 v) * k := by
      simp only [D, Q, Nat.mul_left_comm c (sumFin lam) S]; exact hEc.symm
    have h2 : sumFin (fun v => lam v * cornerC c0 c1 v) ≤ W2.sum := by
      rw [combineWeights_sum lam _ _ (fun v => (hcw v).2.2.1)]
      exact sumFin_le (fun v => Nat.mul_le_mul_left (lam v) (hcw v).2.2.2.2.2.2.2.2.1)
    have h3 := Nat.mul_le_mul_right k h2
    dsimp only [c] at h1; omega
  have hcov3 : g.Q0.length ≤ U3.sum := by
    apply sum_caps_ge W3 k D hDpos
    rw [hq0eq]
    have h1 : (k - (b + c)) * D = sumFin lam * ((k - (b + c)) * S) := by
      simp only [D, Q, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have h2 : sumFin (fun v => lam v * (S - (cornerB b0 b1 v + cornerC c0 c1 v))) ≤ W3.sum := by
      rw [combineWeights_sum lam _ _ (fun v => (hcw v).2.2.2.1)]
      exact sumFin_le (fun v => Nat.mul_le_mul_left (lam v) (hcw v).2.2.2.2.2.2.2.2.2.1)
    have h3 := Nat.mul_le_mul_right k h2
    rw [h1]; exact Nat.le_trans hCq0 h3
  have hcov4 : g.Q1.length ≤ U4.sum := by
    apply sum_caps_ge W4 k D hDpos
    rw [hq1eq]
    have h1 : (k - (x + c)) * D = sumFin lam * ((k - (x + c)) * S) := by
      simp only [D, Q, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have h2 : sumFin (fun v => lam v * (S - (cornerX x0 x1 v + cornerC c0 c1 v))) ≤ W4.sum := by
      rw [combineWeights_sum lam _ _ (fun v => (hcw v).2.2.2.2.1)]
      exact sumFin_le (fun v => Nat.mul_le_mul_left (lam v) (hcw v).2.2.2.2.2.2.2.2.2.2.1)
    have h3 := Nat.mul_le_mul_right k h2
    rw [h1]; exact Nat.le_trans hCq1 h3
  have hcov5 : g.Q2.length ≤ U5.sum := by
    apply sum_caps_ge W5 k D hDpos
    rw [hq2eq]
    have h1 : (k - (x + b)) * D = sumFin lam * ((k - (x + b)) * S) := by
      simp only [D, Q, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have h2 : sumFin (fun v => lam v * (S - (cornerX x0 x1 v + cornerB b0 b1 v))) ≤ W5.sum := by
      rw [combineWeights_sum lam _ _ (fun v => (hcw v).2.2.2.2.2.1)]
      exact sumFin_le (fun v => Nat.mul_le_mul_left (lam v) (hcw v).2.2.2.2.2.2.2.2.2.2.2.1)
    have h3 := Nat.mul_le_mul_right k h2
    rw [h1]; exact Nat.le_trans hCq2 h3
  let ch0 := chunkList g.P0 U0
  let ch1 := chunkList g.P1 U1
  let ch2 := chunkList g.P2 U2
  let ch3 := chunkList g.Q0 U3
  let ch4 := chunkList g.Q1 U4
  let ch5 := chunkList g.Q2 U5
  let binOf : Fin 4 → List α := fun j =>
    unionAll (
      selectBinChunks T.m0 ch0 j.val ++
      selectBinChunks T.m1 ch1 j.val ++
      selectBinChunks T.m2 ch2 j.val ++
      selectBinChunks T.m3 ch3 j.val ++
      selectBinChunks T.m4 ch4 j.val ++
      selectBinChunks T.m5 ch5 j.val)
  have hbin_nd : ∀ j, (binOf j).Nodup := by
    intro j
    apply nodup_unionAll
    intro l hl
    simp only [List.mem_append] at hl
    rcases hl with (((((h | h) | h) | h) | h) | h)
    · exact selectBinChunks_nodup _ _ _ (chunkList_nodup (g.P0_nodup hu) U0) l h
    · exact selectBinChunks_nodup _ _ _ (chunkList_nodup (g.P1_nodup hu) U1) l h
    · exact selectBinChunks_nodup _ _ _ (chunkList_nodup (g.P2_nodup hu) U2) l h
    · exact selectBinChunks_nodup _ _ _ (chunkList_nodup (g.Q0_nodup hu) U3) l h
    · exact selectBinChunks_nodup _ _ _ (chunkList_nodup (g.Q1_nodup hu) U4) l h
    · exact selectBinChunks_nodup _ _ _ (chunkList_nodup (g.Q2_nodup hu) U5) l h
  have hbin_len : ∀ j : Fin 4, (binOf j).length ≤ A * k / S + 9 := by
    intro j
    have h1 := length_unionAll_le (
      selectBinChunks T.m0 ch0 j.val ++
      selectBinChunks T.m1 ch1 j.val ++
      selectBinChunks T.m2 ch2 j.val ++
      selectBinChunks T.m3 ch3 j.val ++
      selectBinChunks T.m4 ch4 j.val ++
      selectBinChunks T.m5 ch5 j.val)
    simp only [List.map_append, list_sum_append] at h1
    have hl0 := selectBinChunks_len_le g.P0 T.m0 U0 j.val (by simp [U0, W0, combineWeights_length])
    have hl1 := selectBinChunks_len_le g.P1 T.m1 U1 j.val (by simp [U1, W1, combineWeights_length])
    have hl2 := selectBinChunks_len_le g.P2 T.m2 U2 j.val (by simp [U2, W2, combineWeights_length])
    have hl3 := selectBinChunks_len_le g.Q0 T.m3 U3 j.val (by simp [U3, W3, combineWeights_length])
    have hl4 := selectBinChunks_len_le g.Q1 T.m4 U4 j.val (by simp [U4, W4, combineWeights_length])
    have hl5 := selectBinChunks_len_le g.Q2 T.m5 U5 j.val (by simp [U5, W5, combineWeights_length])
    have hc0 := binLoadList_caps T.m0 W0 k D j.val hDpos (combineWeights_length _ _ _)
    have hc1 := binLoadList_caps T.m1 W1 k D j.val hDpos (combineWeights_length _ _ _)
    have hc2 := binLoadList_caps T.m2 W2 k D j.val hDpos (combineWeights_length _ _ _)
    have hc3 := binLoadList_caps T.m3 W3 k D j.val hDpos (combineWeights_length _ _ _)
    have hc4 := binLoadList_caps T.m4 W4 k D j.val hDpos (combineWeights_length _ _ _)
    have hc5 := binLoadList_caps T.m5 W5 k D j.val hDpos (combineWeights_length _ _ _)
    have hdiv_sum := sum_div_le_div_sum hDpos
      [binLoadList T.m0 W0 j.val * k, binLoadList T.m1 W1 j.val * k,
       binLoadList T.m2 W2 j.val * k, binLoadList T.m3 W3 j.val * k,
       binLoadList T.m4 W4 j.val * k, binLoadList T.m5 W5 j.val * k]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hdiv_sum
    have hWsum : binLoadList T.m0 W0 j.val + binLoadList T.m1 W1 j.val +
        binLoadList T.m2 W2 j.val + binLoadList T.m3 W3 j.val +
        binLoadList T.m4 W4 j.val + binLoadList T.m5 W5 j.val ≤ Q * A := by
      rw [binLoadList_combine lam T.m0 _ j.val (fun v => (hcw v).1),
          binLoadList_combine lam T.m1 _ j.val (fun v => (hcw v).2.1),
          binLoadList_combine lam T.m2 _ j.val (fun v => (hcw v).2.2.1),
          binLoadList_combine lam T.m3 _ j.val (fun v => (hcw v).2.2.2.1),
          binLoadList_combine lam T.m4 _ j.val (fun v => (hcw v).2.2.2.2.1),
          binLoadList_combine lam T.m5 _ j.val (fun v => (hcw v).2.2.2.2.2.1)]
      simp only [← sumFin_add, Q, ← sumFin_mul_right]
      apply sumFin_le
      intro v
      simp only [← Nat.mul_add]
      exact Nat.mul_le_mul_left (lam v) ((hcw v).2.2.2.2.2.2.2.2.2.2.2.2 j)
    have htot_div : (binLoadList T.m0 W0 j.val * k + (binLoadList T.m1 W1 j.val * k +
        (binLoadList T.m2 W2 j.val * k + (binLoadList T.m3 W3 j.val * k +
        (binLoadList T.m4 W4 j.val * k + binLoadList T.m5 W5 j.val * k))))) / D ≤ A * k / S := by
      have hfactor : binLoadList T.m0 W0 j.val * k + (binLoadList T.m1 W1 j.val * k +
          (binLoadList T.m2 W2 j.val * k + (binLoadList T.m3 W3 j.val * k +
          (binLoadList T.m4 W4 j.val * k + binLoadList T.m5 W5 j.val * k)))) ≤ Q * (A * k) := by
        have hf : (binLoadList T.m0 W0 j.val + binLoadList T.m1 W1 j.val +
            binLoadList T.m2 W2 j.val + binLoadList T.m3 W3 j.val +
            binLoadList T.m4 W4 j.val + binLoadList T.m5 W5 j.val) * k ≤ Q * A * k :=
          Nat.mul_le_mul_right k hWsum
        simp only [Nat.add_mul, Nat.mul_assoc] at hf
        omega
      have hd1 := nat_div_le_div_right (c := D) hfactor
      dsimp only [D] at hd1 ⊢
      rw [Nat.mul_div_mul_left (A * k) S hQpos] at hd1
      exact hd1
    have hcnt := hcnt9 j
    have hsum_sel : (binOf j).length ≤
        binLoadList T.m0 U0 j.val + binLoadList T.m1 U1 j.val +
        binLoadList T.m2 U2 j.val + binLoadList T.m3 U3 j.val +
        binLoadList T.m4 U4 j.val + binLoadList T.m5 U5 j.val := by
      have hb : (binOf j).length ≤
          ((selectBinChunks T.m0 ch0 j.val).map List.length).sum +
          ((selectBinChunks T.m1 ch1 j.val).map List.length).sum +
          ((selectBinChunks T.m2 ch2 j.val).map List.length).sum +
          ((selectBinChunks T.m3 ch3 j.val).map List.length).sum +
          ((selectBinChunks T.m4 ch4 j.val).map List.length).sum +
          ((selectBinChunks T.m5 ch5 j.val).map List.length).sum := h1
      dsimp only [ch0, ch1, ch2, ch3, ch4, ch5] at hb
      omega
    dsimp only [U0, U1, U2, U3, U4, U5] at hsum_sel
    omega
  obtain ⟨E, hEH, hEmiss⟩ := avoid_fin_family havoid binOf hbin_nd hbin_len
  obtain ⟨u, v, huv⟩ := hprop (mkTuple3 g.A1 g.A2 g.A3 E) (mkTuple3_H g.h1 g.h2 g.h3 hEH)
  have hu1 : u ∈ g.A1 ∨ v ∈ g.A1 := by simpa [mkTuple3_eval_A1] using huv ⟨4, by omega⟩
  have hu2 : u ∈ g.A2 ∨ v ∈ g.A2 := by simpa [mkTuple3_eval_A2] using huv ⟨5, by omega⟩
  have hu3 : u ∈ g.A3 ∨ v ∈ g.A3 := by simpa [mkTuple3_eval_A3] using huv ⟨6, by omega⟩
  have hEhit : ∀ j : Fin 4, u ∈ E j ∨ v ∈ E j := fun j => by
    simpa [mkTuple3_eval_bin] using huv ⟨j.val, by omega⟩
  have hkill_pair : ∀ {m1 m2 : Nat}, m1 < 16 → (m1 &&& m2) ≠ 0 →
      (∀ j : Fin 4, hasBit m1 j.val = true → u ∈ binOf j) →
      (∀ j : Fin 4, hasBit m2 j.val = true → v ∈ binOf j) → False := by
    intro m1 m2 hm1 hne huB hvB
    obtain ⟨j, hj1, hj2⟩ := exists_bit_of_and_pos (B := 4) hm1 hne
    rcases hEhit j with huE | hvE
    · exact hEmiss j u (huB j hj1) huE
    · exact hEmiss j v (hvB j hj2) hvE
  have hmask_P0 : ∀ z ∈ g.P0, ∃ m ∈ T.m0, ∀ j : Fin 4, hasBit m j.val = true → z ∈ binOf j := by
    intro z hz
    obtain ⟨i, hi, hmem⟩ := chunkList_cover U0 hcov0 hz
    have him : i < T.m0.length := by simpa [U0, W0, combineWeights_length] using hi
    refine ⟨T.m0[i]'him, List.getElem_mem _, fun j hj => ?_⟩
    apply mem_unionAll.mpr
    refine ⟨ch0[i]'(by simp [ch0, chunkList_length, U0, W0, combineWeights_length, him]), ?_, hmem⟩
    have hs := selectBinChunks_mem T.m0 ch0 j.val (by simp [ch0, chunkList_length, U0, W0, combineWeights_length]) him hj
    simp [hs]
  have hmask_P1 : ∀ z ∈ g.P1, ∃ m ∈ T.m1, ∀ j : Fin 4, hasBit m j.val = true → z ∈ binOf j := by
    intro z hz
    obtain ⟨i, hi, hmem⟩ := chunkList_cover U1 hcov1 hz
    have him : i < T.m1.length := by simpa [U1, W1, combineWeights_length] using hi
    refine ⟨T.m1[i]'him, List.getElem_mem _, fun j hj => ?_⟩
    apply mem_unionAll.mpr
    refine ⟨ch1[i]'(by simp [ch1, chunkList_length, U1, W1, combineWeights_length, him]), ?_, hmem⟩
    have hs := selectBinChunks_mem T.m1 ch1 j.val (by simp [ch1, chunkList_length, U1, W1, combineWeights_length]) him hj
    simp [hs]
  have hmask_P2 : ∀ z ∈ g.P2, ∃ m ∈ T.m2, ∀ j : Fin 4, hasBit m j.val = true → z ∈ binOf j := by
    intro z hz
    obtain ⟨i, hi, hmem⟩ := chunkList_cover U2 hcov2 hz
    have him : i < T.m2.length := by simpa [U2, W2, combineWeights_length] using hi
    refine ⟨T.m2[i]'him, List.getElem_mem _, fun j hj => ?_⟩
    apply mem_unionAll.mpr
    refine ⟨ch2[i]'(by simp [ch2, chunkList_length, U2, W2, combineWeights_length, him]), ?_, hmem⟩
    have hs := selectBinChunks_mem T.m2 ch2 j.val (by simp [ch2, chunkList_length, U2, W2, combineWeights_length]) him hj
    simp [hs]
  have hmask_Q0 : ∀ z ∈ g.Q0, ∃ m ∈ T.m3, ∀ j : Fin 4, hasBit m j.val = true → z ∈ binOf j := by
    intro z hz
    obtain ⟨i, hi, hmem⟩ := chunkList_cover U3 hcov3 hz
    have him : i < T.m3.length := by simpa [U3, W3, combineWeights_length] using hi
    refine ⟨T.m3[i]'him, List.getElem_mem _, fun j hj => ?_⟩
    apply mem_unionAll.mpr
    refine ⟨ch3[i]'(by simp [ch3, chunkList_length, U3, W3, combineWeights_length, him]), ?_, hmem⟩
    have hs := selectBinChunks_mem T.m3 ch3 j.val (by simp [ch3, chunkList_length, U3, W3, combineWeights_length]) him hj
    simp [hs]
  have hmask_Q1 : ∀ z ∈ g.Q1, ∃ m ∈ T.m4, ∀ j : Fin 4, hasBit m j.val = true → z ∈ binOf j := by
    intro z hz
    obtain ⟨i, hi, hmem⟩ := chunkList_cover U4 hcov4 hz
    have him : i < T.m4.length := by simpa [U4, W4, combineWeights_length] using hi
    refine ⟨T.m4[i]'him, List.getElem_mem _, fun j hj => ?_⟩
    apply mem_unionAll.mpr
    refine ⟨ch4[i]'(by simp [ch4, chunkList_length, U4, W4, combineWeights_length, him]), ?_, hmem⟩
    have hs := selectBinChunks_mem T.m4 ch4 j.val (by simp [ch4, chunkList_length, U4, W4, combineWeights_length]) him hj
    simp [hs]
  have hmask_Q2 : ∀ z ∈ g.Q2, ∃ m ∈ T.m5, ∀ j : Fin 4, hasBit m j.val = true → z ∈ binOf j := by
    intro z hz
    obtain ⟨i, hi, hmem⟩ := chunkList_cover U5 hcov5 hz
    have him : i < T.m5.length := by simpa [U5, W5, combineWeights_length] using hi
    refine ⟨T.m5[i]'him, List.getElem_mem _, fun j hj => ?_⟩
    apply mem_unionAll.mpr
    refine ⟨ch5[i]'(by simp [ch5, chunkList_length, U5, W5, combineWeights_length, him]), ?_, hmem⟩
    have hs := selectBinChunks_mem T.m5 ch5 j.val (by simp [ch5, chunkList_length, U5, W5, combineWeights_length]) him hj
    simp [hs]
  have hand_comm : ∀ x y : Nat, (x &&& y) ≠ 0 → (y &&& x) ≠ 0 := by
    intro x y h; rwa [Nat.and_comm]
  rcases g.classify_2transversal hu1 hu2 hu3 with
    ⟨huP0, hvP1 | hvP2 | hvQ0⟩ | ⟨hvP0, huP1 | huP2 | huQ0⟩ |
    ⟨huP1, hvP2 | hvQ1⟩ | ⟨hvP1, huP2 | huQ1⟩ |
    ⟨huP2, hvQ2⟩ | ⟨hvP2, huQ2⟩
  · obtain ⟨m1, hm1, huB⟩ := hmask_P0 u huP0
    obtain ⟨m2, hm2, hvB⟩ := hmask_P1 v hvP1
    exact hkill_pair (hlt0 m1 hm1) (allInter_spec hi01 hm1 hm2) huB hvB
  · obtain ⟨m1, hm1, huB⟩ := hmask_P0 u huP0
    obtain ⟨m2, hm2, hvB⟩ := hmask_P2 v hvP2
    exact hkill_pair (hlt0 m1 hm1) (allInter_spec hi02 hm1 hm2) huB hvB
  · obtain ⟨m1, hm1, huB⟩ := hmask_P0 u huP0
    obtain ⟨m2, hm2, hvB⟩ := hmask_Q0 v hvQ0
    exact hkill_pair (hlt0 m1 hm1) (allInter_spec hi03 hm1 hm2) huB hvB
  · obtain ⟨m1, hm1, huB⟩ := hmask_P1 u huP1
    obtain ⟨m2, hm2, hvB⟩ := hmask_P0 v hvP0
    exact hkill_pair (hlt1 m1 hm1) (hand_comm _ _ (allInter_spec hi01 hm2 hm1)) huB hvB
  · obtain ⟨m1, hm1, huB⟩ := hmask_P2 u huP2
    obtain ⟨m2, hm2, hvB⟩ := hmask_P0 v hvP0
    exact hkill_pair (hlt2 m1 hm1) (hand_comm _ _ (allInter_spec hi02 hm2 hm1)) huB hvB
  · obtain ⟨m1, hm1, huB⟩ := hmask_Q0 u huQ0
    obtain ⟨m2, hm2, hvB⟩ := hmask_P0 v hvP0
    exact hkill_pair (hlt3 m1 hm1) (hand_comm _ _ (allInter_spec hi03 hm2 hm1)) huB hvB
  · obtain ⟨m1, hm1, huB⟩ := hmask_P1 u huP1
    obtain ⟨m2, hm2, hvB⟩ := hmask_P2 v hvP2
    exact hkill_pair (hlt1 m1 hm1) (allInter_spec hi12 hm1 hm2) huB hvB
  · obtain ⟨m1, hm1, huB⟩ := hmask_P1 u huP1
    obtain ⟨m2, hm2, hvB⟩ := hmask_Q1 v hvQ1
    exact hkill_pair (hlt1 m1 hm1) (allInter_spec hi14 hm1 hm2) huB hvB
  · obtain ⟨m1, hm1, huB⟩ := hmask_P2 u huP2
    obtain ⟨m2, hm2, hvB⟩ := hmask_P1 v hvP1
    exact hkill_pair (hlt2 m1 hm1) (hand_comm _ _ (allInter_spec hi12 hm2 hm1)) huB hvB
  · obtain ⟨m1, hm1, huB⟩ := hmask_Q1 u huQ1
    obtain ⟨m2, hm2, hvB⟩ := hmask_P1 v hvP1
    exact hkill_pair (hlt4 m1 hm1) (hand_comm _ _ (allInter_spec hi14 hm2 hm1)) huB hvB
  · obtain ⟨m1, hm1, huB⟩ := hmask_P2 u huP2
    obtain ⟨m2, hm2, hvB⟩ := hmask_Q2 v hvQ2
    exact hkill_pair (hlt2 m1 hm1) (allInter_spec hi25 hm1 hm2) huB hvB
  · obtain ⟨m1, hm1, huB⟩ := hmask_Q2 u huQ2
    obtain ⟨m2, hm2, hvB⟩ := hmask_P2 v hvP2
    exact hkill_pair (hlt5 m1 hm1) (hand_comm _ _ (allInter_spec hi25 hm2 hm1)) huB hvB

end Erdos644
