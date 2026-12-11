/-
  Erdos644/Basic.lean
  Pure Lean 4 core foundations (zero external dependencies) for Erdős Problem #644:
  - Finite k-sets represented as duplicate-free lists over any `[DecidableEq α]`
  - Transversals, property (r, 2) (both tuple and distinct-edge conventions), avoidability
  - Exact 3-supply-node integer network flow / Hall theorem for arbitrary number of bins B
  - Good-triple partition and exact scaled polytope avoidance lemma
  - 8-corner trilinear convexity lemma (pure `Nat` arithmetic)
-/

namespace Erdos644

/-! ### 1. List-set operations and cardinality lemmas -/

section ListSets

def interL {α : Type} [DecidableEq α] (A B : List α) : List α :=
  A.filter (fun x => decide (x ∈ B))

def diffL {α : Type} [DecidableEq α] (A B : List α) : List α :=
  A.filter (fun x => decide (x ∉ B))

def unionL {α : Type} [DecidableEq α] (A B : List α) : List α :=
  A ++ diffL B A

theorem mem_interL {α : Type} [DecidableEq α] {A B : List α} {x : α} :
    x ∈ interL A B ↔ x ∈ A ∧ x ∈ B := by
  simp [interL]

theorem mem_diffL {α : Type} [DecidableEq α] {A B : List α} {x : α} :
    x ∈ diffL A B ↔ x ∈ A ∧ x ∉ B := by
  simp [diffL]

theorem mem_unionL {α : Type} [DecidableEq α] {A B : List α} {x : α} :
    x ∈ unionL A B ↔ x ∈ A ∨ x ∈ B := by
  simp only [unionL, List.mem_append, mem_diffL]
  by_cases hx : x ∈ A <;> simp [hx]

theorem nodup_filter {α : Type} {l : List α} {p : α → Bool} (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases hp : p a
    · exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

theorem nodup_interL {α : Type} [DecidableEq α] {A B : List α} (hA : A.Nodup) :
    (interL A B).Nodup :=
  nodup_filter hA

theorem nodup_diffL {α : Type} [DecidableEq α] {A B : List α} (hA : A.Nodup) :
    (diffL A B).Nodup :=
  nodup_filter hA

theorem nodup_append_of_disjoint {α : Type} {A B : List α} (hA : A.Nodup) (hB : B.Nodup)
    (hdisj : ∀ x, x ∈ A → x ∉ B) : (A ++ B).Nodup := by
  induction A with
  | nil => simpa using hB
  | cons a t ih =>
    rw [List.nodup_cons] at hA
    simp only [List.cons_append, List.nodup_cons, List.mem_append]
    refine ⟨?_, ih hA.2 (fun x hx => hdisj x (by simp [hx]))⟩
    intro hm
    rcases hm with ht | hb
    · exact hA.1 ht
    · exact hdisj a (by simp) hb

theorem nodup_unionL {α : Type} [DecidableEq α] {A B : List α} (hA : A.Nodup) (hB : B.Nodup) :
    (unionL A B).Nodup := by
  apply nodup_append_of_disjoint hA (nodup_diffL hB)
  intro x hx hxd
  exact (mem_diffL.mp hxd).2 hx

theorem length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem length_interL_add_diffL {α : Type} [DecidableEq α] (A B : List α) :
    (interL A B).length + (diffL A B).length = A.length := by
  have h := length_filter_add_not A (fun x => decide (x ∈ B))
  have heq : A.filter (fun x => !decide (x ∈ B)) = diffL A B := by
    simp only [diffL]
    congr 1
    funext x
    by_cases hx : x ∈ B <;> simp [hx]
  rw [heq] at h
  exact h

theorem length_unionL_le {α : Type} [DecidableEq α] (A B : List α) :
    (unionL A B).length ≤ A.length + B.length := by
  simp only [unionL, List.length_append]
  have h := length_interL_add_diffL B A
  omega

theorem length_sublist_le_of_nodup {α : Type} [DecidableEq α] {A B : List α}
    (hA : A.Nodup) (hsub : ∀ x, x ∈ A → x ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hA
    have haB : a ∈ B := hsub a (by simp)
    have hsplit : (B.filter (fun x => decide (x = a))).length +
        (B.filter (fun x => decide (x ≠ a))).length = B.length := by
      have h := length_filter_add_not B (fun x => decide (x = a))
      have heq : B.filter (fun x => !decide (x = a)) = B.filter (fun x => decide (x ≠ a)) := by
        congr 1; funext x; by_cases hx : x = a <;> simp [hx]
      rw [heq] at h; exact h
    have hpos : (B.filter (fun x => decide (x = a))).length ≥ 1 := by
      have hm : a ∈ B.filter (fun x => decide (x = a)) := by simp [haB]
      cases hf : B.filter (fun x => decide (x = a)) with
      | nil => simp [hf] at hm
      | cons _ _ => simp
    have ht : t.length ≤ (B.filter (fun x => decide (x ≠ a))).length := by
      apply ih hA.2
      intro x hx
      have hne : x ≠ a := fun h => hA.1 (h ▸ hx)
      simp [hsub x (by simp [hx]), hne]
    simp only [List.length_cons]
    omega

theorem length_eq_of_nodup_iff {α : Type} [DecidableEq α] {A B : List α}
    (hA : A.Nodup) (hB : B.Nodup) (hiff : ∀ x, x ∈ A ↔ x ∈ B) : A.length = B.length :=
  Nat.le_antisymm
    (length_sublist_le_of_nodup hA (fun x hx => (hiff x).mp hx))
    (length_sublist_le_of_nodup hB (fun x hx => (hiff x).mpr hx))

theorem length_interL_comm {α : Type} [DecidableEq α] {A B : List α}
    (hA : A.Nodup) (hB : B.Nodup) : (interL A B).length = (interL B A).length := by
  apply length_eq_of_nodup_iff (nodup_interL hA) (nodup_interL hB)
  intro x; simp [mem_interL, And.comm]

theorem nodup_take {α : Type} {A : List α} (hA : A.Nodup) (n : Nat) : (A.take n).Nodup := by
  induction A generalizing n with
  | nil => simp
  | cons a t ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [List.nodup_cons] at hA
      simp only [List.take_succ_cons, List.nodup_cons]
      exact ⟨fun hm => hA.1 (List.mem_of_mem_take hm), ih hA.2 m⟩

theorem nodup_drop {α : Type} {A : List α} (hA : A.Nodup) (n : Nat) : (A.drop n).Nodup := by
  induction A generalizing n with
  | nil => simp
  | cons a t ih =>
    cases n with
    | zero => simpa using hA
    | succ m =>
      rw [List.nodup_cons] at hA
      simp only [List.drop_succ_cons]
      exact ih hA.2 m

theorem mem_take_or_drop {α : Type} {A : List α} (n : Nat) {x : α} (hx : x ∈ A) :
    x ∈ A.take n ∨ x ∈ A.drop n := by
  rw [← List.mem_append, List.take_append_drop]
  exact hx

theorem exists_subset_of_length {α : Type} {A : List α} (hA : A.Nodup) {n : Nat}
    (hn : n ≤ A.length) :
    ∃ U : List α, U.Nodup ∧ U.length = n ∧ ∀ x, x ∈ U → x ∈ A := by
  refine ⟨A.take n, nodup_take hA n, ?_, fun x hx => List.mem_of_mem_take hx⟩
  simp [List.length_take, Nat.min_eq_left hn]

/-- Partition a list `A` sequentially into chunks bounded by `caps : List Nat`,
    whenever `A.length ≤ caps.sum`. -/
def chunkList {α : Type} (A : List α) : List Nat → List (List α)
  | [] => []
  | c :: cs => A.take c :: chunkList (A.drop c) cs

theorem chunkList_length {α : Type} (A : List α) (caps : List Nat) :
    (chunkList A caps).length = caps.length := by
  induction caps generalizing A with
  | nil => simp [chunkList]
  | cons c cs ih => simp [chunkList, ih]

theorem chunkList_nodup {α : Type} {A : List α} (hA : A.Nodup) (caps : List Nat) :
    ∀ chunk, chunk ∈ chunkList A caps → chunk.Nodup := by
  induction caps generalizing A with
  | nil => simp [chunkList]
  | cons c cs ih =>
    intro chunk hc
    simp only [chunkList, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact nodup_take hA c
    · exact ih (nodup_drop hA c) chunk hc

theorem chunkList_sub {α : Type} {A : List α} (caps : List Nat) :
    ∀ chunk, chunk ∈ chunkList A caps → ∀ x, x ∈ chunk → x ∈ A := by
  induction caps generalizing A with
  | nil => simp [chunkList]
  | cons c cs ih =>
    intro chunk hc x hx
    simp only [chunkList, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact List.mem_of_mem_take hx
    · exact List.mem_of_mem_drop (ih (A := A.drop c) chunk hc x hx)

theorem chunkList_get_length_le {α : Type} (A : List α) (caps : List Nat)
    (i : Nat) (hi : i < caps.length) :
    ((chunkList A caps)[i]'(by rw [chunkList_length]; exact hi)).length ≤ caps[i]'hi := by
  induction caps generalizing A i with
  | nil => cases hi
  | cons c cs ih =>
    cases i with
    | zero =>
      simp only [chunkList, List.getElem_cons_zero, List.length_take]
      exact Nat.min_le_left c A.length
    | succ j =>
      simp only [chunkList, List.getElem_cons_succ]
      exact ih (A.drop c) j (Nat.lt_of_succ_lt_succ hi)

theorem chunkList_cover {α : Type} {A : List α} (caps : List Nat) (hsum : A.length ≤ caps.sum)
    {x : α} (hx : x ∈ A) :
    ∃ (i : Nat) (hi : i < caps.length),
      x ∈ (chunkList A caps)[i]'(by rw [chunkList_length]; exact hi) := by
  induction caps generalizing A with
  | nil =>
    simp only [List.sum_nil] at hsum
    cases A with
    | nil => simp at hx
    | cons _ _ => simp at hsum
  | cons c cs ih =>
    rcases mem_take_or_drop c hx with h1 | h2
    · exact ⟨0, by simp, by simp [chunkList, h1]⟩
    · have hdrop : (A.drop c).length ≤ cs.sum := by
        simp only [List.length_drop, List.sum_cons] at hsum ⊢
        omega
      obtain ⟨j, hj, hmem⟩ := ih hdrop h2
      exact ⟨j + 1, Nat.succ_lt_succ hj, by simp [chunkList, hmem]⟩

/-- Deduplicated union of a list of lists. -/
def unionAll {α : Type} [DecidableEq α] : List (List α) → List α
  | [] => []
  | l :: ls => unionL l (unionAll ls)

theorem nodup_unionAll {α : Type} [DecidableEq α] {ls : List (List α)}
    (h : ∀ l, l ∈ ls → l.Nodup) : (unionAll ls).Nodup := by
  induction ls with
  | nil => simp [unionAll]
  | cons l rest ih =>
    simp only [unionAll]
    exact nodup_unionL (h l (by simp)) (ih (fun m hm => h m (by simp [hm])))

theorem mem_unionAll {α : Type} [DecidableEq α] {ls : List (List α)} {x : α} :
    x ∈ unionAll ls ↔ ∃ l, l ∈ ls ∧ x ∈ l := by
  induction ls with
  | nil => simp [unionAll]
  | cons l rest ih =>
    simp only [unionAll, mem_unionL, ih, List.mem_cons]
    constructor
    · intro hx
      rcases hx with h | ⟨m, hm, hxm⟩
      · exact ⟨l, Or.inl rfl, h⟩
      · exact ⟨m, Or.inr hm, hxm⟩
    · rintro ⟨m, rfl | hm, hxm⟩
      · exact Or.inl hxm
      · exact Or.inr ⟨m, hm, hxm⟩

theorem length_unionAll_le {α : Type} [DecidableEq α] (ls : List (List α)) :
    (unionAll ls).length ≤ (ls.map List.length).sum := by
  induction ls with
  | nil => simp [unionAll]
  | cons l rest ih =>
    simp only [unionAll, List.map_cons, List.sum_cons]
    have h := length_unionL_le l (unionAll rest)
    omega

theorem nodup_getElem_inj {α : Type} {L : List α} (hnd : L.Nodup)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length) (heq : L[i]'hi = L[j]'hj) : i = j := by
  induction L generalizing i j with
  | nil => cases hi
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hmem : a ∈ t := heq ▸ List.getElem_mem _
        exact False.elim (hnd.1 hmem)
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hmem : a ∈ t := heq.symm ▸ List.getElem_mem _
        exact False.elim (hnd.1 hmem)
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

end ListSets

/-! ### 2. Hypergraph definitions and basic equivalences -/

section Hypergraph

def IsKUniform {α : Type} (H : List α → Prop) (k : Nat) : Prop :=
  ∀ A, H A → A.Nodup ∧ A.length = k

def IsTransversal {α : Type} (H : List α → Prop) (T : List α) : Prop :=
  T.Nodup ∧ ∀ A, H A → ∃ x, x ∈ T ∧ x ∈ A

def HasProp2 {α : Type} (H : List α → Prop) (r : Nat) : Prop :=
  ∀ f : Fin r → List α, (∀ i, H (f i)) → ∃ x y : α, ∀ i : Fin r, x ∈ f i ∨ y ∈ f i

def HasProp2Distinct {α : Type} (H : List α → Prop) (r : Nat) : Prop :=
  ∀ f : Fin r → List α, (∀ i j, f i = f j → i = j) → (∀ i, H (f i)) →
    ∃ x y : α, ∀ i : Fin r, x ∈ f i ∨ y ∈ f i

def Avoidable {α : Type} (H : List α → Prop) (bound : Nat) : Prop :=
  ∀ T : List α, T.Nodup → T.length ≤ bound → ∃ A, H A ∧ ∀ x, x ∈ T → x ∉ A

theorem exists_transversal_or_avoidable {α : Type} (H : List α → Prop) (bound : Nat) :
    (∃ T : List α, IsTransversal H T ∧ T.length ≤ bound) ∨ Avoidable H bound := by
  by_cases h : ∃ T : List α, IsTransversal H T ∧ T.length ≤ bound
  · exact Or.inl h
  · right
    intro T hnd hlen
    apply Classical.byContradiction
    intro hno
    apply h
    refine ⟨T, ⟨hnd, ?_⟩, hlen⟩
    intro A hA
    apply Classical.byContradiction
    intro hmiss
    apply hno
    refine ⟨A, hA, ?_⟩
    intro x hxT hxA
    exact hmiss ⟨x, hxT, hxA⟩

theorem avoid_of_le {α : Type} {H : List α → Prop} {b1 b2 : Nat}
    (h : Avoidable H b2) (hle : b1 ≤ b2) : Avoidable H b1 :=
  fun T hnd hlen => h T hnd (Nat.le_trans hlen hle)

/-- From `Avoidable H bound` with `k ≥ 1`, we can construct `n ≤ bound + 1` pairwise distinct edges. -/
theorem exists_distinct_edges {α : Type} [DecidableEq α] {H : List α → Prop} {k bound : Nat}
    (hk : k ≥ 1) (hunif : IsKUniform H k) (havoid : Avoidable H bound) :
    ∀ n : Nat, n ≤ bound + 1 →
      ∃ L : List (List α), L.Nodup ∧ L.length = n ∧ ∀ A, A ∈ L → H A := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨[], by simp, rfl, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨L, hnd, hlen, hmem⟩ := ih (Nat.le_trans (Nat.le_succ m) hm)
    have hex_reps : ∃ T : List α, T.Nodup ∧ T.length ≤ L.length ∧
        ∀ A, A ∈ L → ∃ x, x ∈ T ∧ x ∈ A := by
      clear hnd hlen hm ih
      induction L with
      | nil => exact ⟨[], by simp, by simp, by simp⟩
      | cons E rest ihR =>
        obtain ⟨T, hTnd, hTlen, hThit⟩ := ihR (fun A hA => hmem A (by simp [hA]))
        have hE : H E := hmem E (by simp)
        have hElen : E.length = k := (hunif E hE).2
        cases E with
        | nil => simp at hElen; omega
        | cons v vs =>
          by_cases hv : v ∈ T
          · refine ⟨T, hTnd, Nat.le_trans hTlen (Nat.le_succ _), ?_⟩
            intro A hA
            simp only [List.mem_cons] at hA
            rcases hA with rfl | hA
            · exact ⟨v, hv, by simp⟩
            · exact hThit A hA
          · refine ⟨v :: T, List.nodup_cons.mpr ⟨hv, hTnd⟩, by simp; omega, ?_⟩
            intro A hA
            simp only [List.mem_cons] at hA
            rcases hA with rfl | hA
            · exact ⟨v, by simp, by simp⟩
            · obtain ⟨x, hxT, hxA⟩ := hThit A hA
              exact ⟨x, by simp [hxT], hxA⟩
    obtain ⟨T, hTnd, hTlen, hThit⟩ := hex_reps
    have hTbound : T.length ≤ bound := by omega
    obtain ⟨Enew, hEnew, hmiss⟩ := havoid T hTnd hTbound
    have hnotmem : Enew ∉ L := by
      intro hin
      obtain ⟨x, hxT, hxE⟩ := hThit Enew hin
      exact hmiss x hxT hxE
    refine ⟨Enew :: L, List.nodup_cons.mpr ⟨hnotmem, hnd⟩, by simp [hlen], ?_⟩
    intro A hA
    simp only [List.mem_cons] at hA
    rcases hA with rfl | hA
    · exact hEnew
    · exact hmem A hA

def finList {β : Type} : {n : Nat} → (Fin n → β) → List β
  | 0, _ => []
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ :: finList (fun i => f i.succ)

theorem finList_length {β : Type} {n : Nat} (f : Fin n → β) : (finList f).length = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finList, ih]

theorem mem_finList {β : Type} {n : Nat} {f : Fin n → β} {y : β} :
    y ∈ finList f ↔ ∃ i : Fin n, f i = y := by
  induction n with
  | zero =>
    simp only [finList, List.not_mem_nil, false_iff]
    rintro ⟨i, _⟩
    exact Fin.elim0 i
  | succ m ih =>
    simp only [finList, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨0, Nat.zero_lt_succ m⟩, rfl⟩
      · exact ⟨i.succ, rfl⟩
    · rintro ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j, rfl⟩

def dedupList {β : Type} [DecidableEq β] : List β → List β
  | [] => []
  | a :: t => if a ∈ t then dedupList t else a :: dedupList t

theorem mem_dedupList {β : Type} [DecidableEq β] {L : List β} {A : β} :
    A ∈ dedupList L ↔ A ∈ L := by
  induction L with
  | nil => simp [dedupList]
  | cons a t ih =>
    simp only [dedupList]
    split
    · rename_i h
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun hx => hx.elim (fun he => he ▸ h) id⟩
    · simp [ih]

theorem nodup_dedupList {β : Type} [DecidableEq β] (L : List β) : (dedupList L).Nodup := by
  induction L with
  | nil => simp [dedupList]
  | cons a t ih =>
    simp only [dedupList]
    split
    · exact ih
    · rename_i h
      rw [List.nodup_cons]
      exact ⟨fun hm => h (mem_dedupList.mp hm), ih⟩

theorem length_dedupList_le {β : Type} [DecidableEq β] (L : List β) :
    (dedupList L).length ≤ L.length := by
  induction L with
  | nil => simp [dedupList]
  | cons a t ih =>
    simp only [dedupList]
    split
    · simp; omega
    · simp; omega

/-- If `HasProp2Distinct H r` and `Avoidable H bound` with `r ≤ bound + 1` (and `k ≥ 1`),
    then `HasProp2 H r` holds for arbitrary (possibly non-injective) `r`-tuples. -/
theorem hasProp2_of_distinct_and_avoidable {α : Type} [DecidableEq α]
    {H : List α → Prop} {k r bound : Nat}
    (hk : k ≥ 1) (hunif : IsKUniform H k) (hdist : HasProp2Distinct H r)
    (havoid : Avoidable H bound) (hr : r ≤ bound + 1) : HasProp2 H r := by
  intro f hf
  obtain ⟨pool, hpool_nd, hpool_len, hpool_H⟩ := exists_distinct_edges hk hunif havoid r hr
  let orig : List (List α) := dedupList (finList f)
  have horig_nd : orig.Nodup := nodup_dedupList _
  have horig_len : orig.length ≤ r := by
    have h1 := length_dedupList_le (finList f)
    rw [finList_length] at h1
    exact h1
  let extra : List (List α) := diffL pool orig
  have hextra_nd : extra.Nodup := nodup_diffL hpool_nd
  have hcombined_nd : (orig ++ extra).Nodup := by
    apply nodup_append_of_disjoint horig_nd hextra_nd
    intro A hA hAe
    exact (mem_diffL.mp hAe).2 hA
  have hcombined_len : r ≤ (orig ++ extra).length := by
    have hsub : ∀ A, A ∈ pool → A ∈ orig ++ extra := by
      intro A hA
      rw [List.mem_append]
      by_cases ho : A ∈ orig
      · exact Or.inl ho
      · exact Or.inr (mem_diffL.mpr ⟨hA, ho⟩)
    have hle := length_sublist_le_of_nodup hpool_nd hsub
    omega
  let padded : List (List α) := (orig ++ extra).take r
  have hpadded_nd : padded.Nodup := nodup_take hcombined_nd r
  have hpadded_len : padded.length = r := by
    simp only [padded, List.length_take]
    exact Nat.min_eq_left hcombined_len
  let g : Fin r → List α := fun i => padded[i.val]'(by rw [hpadded_len]; exact i.isLt)
  have hginj : ∀ i j : Fin r, g i = g j → i = j := by
    intro i j hij
    exact Fin.ext (nodup_getElem_inj hpadded_nd
      (by rw [hpadded_len]; exact i.isLt) (by rw [hpadded_len]; exact j.isLt) hij)
  have hgH : ∀ i : Fin r, H (g i) := by
    intro i
    have hmem : g i ∈ orig ++ extra := List.mem_of_mem_take (List.getElem_mem _)
    rw [List.mem_append] at hmem
    rcases hmem with ho | he
    · have hof := mem_dedupList.mp ho
      obtain ⟨j, hj⟩ := mem_finList.mp hof
      rw [← hj]
      exact hf j
    · exact hpool_H _ (mem_diffL.mp he).1
  obtain ⟨x, y, hxy⟩ := hdist g hginj hgH
  refine ⟨x, y, ?_⟩
  intro i
  have hfi_orig : f i ∈ orig := mem_dedupList.mpr (mem_finList.mpr ⟨i, rfl⟩)
  have hfi_pad : f i ∈ padded := by
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hfi_orig
    have hidx_r : idx < r := Nat.lt_of_lt_of_le hidx horig_len
    have hmem_idx : (orig ++ extra)[idx]'(Nat.lt_of_lt_of_le hidx_r hcombined_len) = f i := by
      rw [List.getElem_append_left hidx, heq]
    have htake : padded[idx]'(by rw [hpadded_len]; exact hidx_r) = f i := by
      simp only [padded, List.getElem_take]
      exact hmem_idx
    rw [← htake]
    exact List.getElem_mem _
  obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hfi_pad
  have hjr : j < r := by rw [hpadded_len] at hj; exact hj
  have hres := hxy ⟨j, hjr⟩
  simpa [g, hgj] using hres

end Hypergraph

/-! ### 3. Bitmasks and 3-Supply-Node Integer Hall / Flow Theorem -/

section IntegerHall

def hasBit (m j : Nat) : Bool := m.testBit j

theorem hasBit_or (m1 m2 j : Nat) :
    hasBit (m1 ||| m2) j = (hasBit m1 j || hasBit m2 j) :=
  Nat.testBit_or m1 m2 j

theorem hasBit_and (m1 m2 j : Nat) :
    hasBit (m1 &&& m2) j = (hasBit m1 j && hasBit m2 j) :=
  Nat.testBit_and m1 m2 j

theorem exists_bit_of_and_pos {m1 m2 B : Nat} (hm1 : m1 < 2 ^ B) (hne : (m1 &&& m2) ≠ 0) :
    ∃ j : Fin B, hasBit m1 j.val = true ∧ hasBit m2 j.val = true := by
  have hlt : (m1 &&& m2) < 2 ^ B := Nat.lt_of_le_of_lt Nat.and_le_left hm1
  have hex : ∃ j : Nat, (m1 &&& m2).testBit j = true := by
    apply Classical.byContradiction
    intro hall
    apply hne
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    cases hb : (m1 &&& m2).testBit j with
    | false => rfl
    | true => exact False.elim (hall ⟨j, hb⟩)
  obtain ⟨j, hj⟩ := hex
  have hjlt : j < B := by
    apply Classical.byContradiction
    intro hge
    have hge' : B ≤ j := Nat.le_of_not_lt hge
    have hpow : 2 ^ B ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hge'
    have hlt2 : (m1 &&& m2) < 2 ^ j := Nat.lt_of_lt_of_le hlt hpow
    have hfalse : (m1 &&& m2).testBit j = false := Nat.testBit_lt_two_pow hlt2
    rw [hfalse] at hj
    cases hj
  rw [Nat.testBit_and, Bool.and_eq_true] at hj
  exact ⟨⟨j, hjlt⟩, hj.1, hj.2⟩

/-- Sum of `f j` over `j : Fin B`. -/
def sumFin : {B : Nat} → (Fin B → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun j => f j.succ)

theorem sumFin_congr {B : Nat} {f g : Fin B → Nat} (h : ∀ j, f j = g j) :
    sumFin f = sumFin g := by
  induction B with
  | zero => rfl
  | succ b ih =>
    simp only [sumFin, h ⟨0, Nat.zero_lt_succ _⟩]
    congr 1
    exact ih (fun j => h j.succ)

theorem sumFin_add {B : Nat} (f g : Fin B → Nat) :
    sumFin (fun j => f j + g j) = sumFin f + sumFin g := by
  induction B with
  | zero => simp [sumFin]
  | succ b ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_le {B : Nat} {f g : Fin B → Nat} (h : ∀ j, f j ≤ g j) :
    sumFin f ≤ sumFin g := by
  induction B with
  | zero => simp [sumFin]
  | succ b ih =>
    simp only [sumFin]
    have h0 := h ⟨0, Nat.zero_lt_succ _⟩
    have hr := ih (fun j => h j.succ)
    omega

theorem sumFin_zero {B : Nat} : sumFin (fun _ : Fin B => 0) = 0 := by
  induction B with
  | zero => rfl
  | succ b ih => simp [sumFin, ih]

theorem sumFin_mul_right {B : Nat} (f : Fin B → Nat) (c : Nat) :
    sumFin (fun j => f j * c) = sumFin f * c := by
  induction B with
  | zero => simp [sumFin]
  | succ b ih => simp only [sumFin, ih, Nat.add_mul]

theorem sumFin_mul_left {B : Nat} (c : Nat) (f : Fin B → Nat) :
    sumFin (fun j => c * f j) = c * sumFin f := by
  induction B with
  | zero => simp [sumFin]
  | succ b ih => simp only [sumFin, ih, Nat.mul_add]

theorem sumFin_single {B : Nat} (k : Fin B) (v : Nat) :
    sumFin (fun j : Fin B => if j = k then v else 0) = v := by
  induction B with
  | zero => exact Fin.elim0 k
  | succ b ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [sumFin]
      have h0eq : (⟨0, Nat.zero_lt_succ b⟩ : Fin (b + 1)) = (0 : Fin (b + 1)) := rfl
      simp only [h0eq, ↓reduceIte]
      have hrest : sumFin (fun j : Fin b => if j.succ = (0 : Fin (b + 1)) then v else 0) = 0 := by
        have hcongr : sumFin (fun j : Fin b => if j.succ = (0 : Fin (b + 1)) then v else 0) =
            sumFin (fun _ : Fin b => 0) := by
          apply sumFin_congr
          intro j
          have hne : j.succ ≠ (0 : Fin (b + 1)) := Fin.succ_ne_zero j
          simp [hne]
        rw [hcongr, sumFin_zero]
      omega
    | succ k' =>
      simp only [sumFin]
      have hne : (⟨0, Nat.zero_lt_succ b⟩ : Fin (b + 1)) ≠ k'.succ :=
        Ne.symm (Fin.succ_ne_zero k')
      simp only [hne, ↓reduceIte, Nat.zero_add]
      have hcongr : sumFin (fun j : Fin b => if j.succ = k'.succ then v else 0) =
          sumFin (fun j : Fin b => if j = k' then v else 0) := by
        apply sumFin_congr
        intro j
        by_cases hj : j = k'
        · subst hj; simp
        · have hns : j.succ ≠ k'.succ := fun h => hj (Fin.succ_inj.mp h)
          simp [hj, hns]
      rw [hcongr, ih k']

def capMask {B : Nat} (c : Fin B → Nat) (m : Nat) : Nat :=
  sumFin (fun j : Fin B => if hasBit m j.val then c j else 0)

theorem capMask_or_le {B : Nat} (c : Fin B → Nat) (m1 m2 : Nat) :
    capMask c (m1 ||| m2) ≤ capMask c m1 + capMask c m2 := by
  simp only [capMask, ← sumFin_add]
  apply sumFin_le
  intro j
  rw [hasBit_or]
  cases hasBit m1 j.val <;> cases hasBit m2 j.val <;> simp

theorem capMask_diff_add {B : Nat} (c : Fin B → Nat) (m1 m2 : Nat) :
    sumFin (fun j : Fin B => if hasBit m1 j.val && !hasBit m2 j.val then c j else 0) +
    capMask c m2 = capMask c (m1 ||| m2) := by
  simp only [capMask, ← sumFin_add]
  apply sumFin_congr
  intro j
  rw [hasBit_or]
  cases hasBit m1 j.val <;> cases hasBit m2 j.val <;> simp

theorem exists_pos_of_sumFin_pos {B : Nat} {f : Fin B → Nat} (h : sumFin f > 0) :
    ∃ j : Fin B, f j > 0 := by
  induction B with
  | zero => simp [sumFin] at h
  | succ b ih =>
    simp only [sumFin] at h
    by_cases h0 : f ⟨0, Nat.zero_lt_succ b⟩ > 0
    · exact ⟨⟨0, Nat.zero_lt_succ b⟩, h0⟩
    · have hrest : sumFin (fun j : Fin b => f j.succ) > 0 := by omega
      obtain ⟨j, hj⟩ := ih hrest
      exact ⟨j.succ, hj⟩

def decAt {B : Nat} (c : Fin B → Nat) (j0 : Fin B) : Fin B → Nat :=
  fun j => if j = j0 then c j - 1 else c j

theorem capMask_decAt {B : Nat} (c : Fin B → Nat) (j0 : Fin B) (hpos : c j0 > 0) (m : Nat) :
    capMask (decAt c j0) m + (if hasBit m j0.val then 1 else 0) = capMask c m := by
  have h1 : (if hasBit m j0.val then 1 else 0) =
      sumFin (fun j : Fin B => if j = j0 then (if hasBit m j0.val then 1 else 0) else 0) :=
    (sumFin_single j0 _).symm
  rw [h1]
  simp only [capMask, ← sumFin_add]
  apply sumFin_congr
  intro j
  by_cases hj : j = j0
  · subst hj
    simp only [decAt, ↓reduceIte]
    cases hasBit m j.val <;> simp <;> omega
  · simp [decAt, hj]

theorem capMask_decAt_le_succ {B : Nat} (c : Fin B → Nat) (j0 : Fin B) (hpos : c j0 > 0) (m : Nat) :
    capMask c m ≤ capMask (decAt c j0) m + 1 := by
  have h := capMask_decAt c j0 hpos m
  cases hb : hasBit m j0.val <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h <;> omega

theorem hall_flow_1 {B : Nat} (q0 m0 : Nat) (c : Fin B → Nat)
    (h0 : q0 ≤ capMask c m0) :
    ∃ x0 : Fin B → Nat,
      (∀ j, hasBit m0 j.val = false → x0 j = 0) ∧
      sumFin x0 = q0 ∧
      (∀ j, x0 j ≤ c j) := by
  induction q0 generalizing c with
  | zero =>
    exact ⟨fun _ => 0, fun _ _ => rfl, sumFin_zero, fun _ => Nat.zero_le _⟩
  | succ q ih =>
    have hpos : sumFin (fun j : Fin B => if hasBit m0 j.val then c j else 0) > 0 := by
      simpa [capMask] using Nat.lt_of_lt_of_le (Nat.zero_lt_succ q) h0
    obtain ⟨j0, hj0⟩ := exists_pos_of_sumFin_pos hpos
    have hbit : hasBit m0 j0.val = true := by
      cases hb : hasBit m0 j0.val
      · simp [hb] at hj0
      · rfl
    have hcpos : c j0 > 0 := by simpa [hbit] using hj0
    have hdec : q ≤ capMask (decAt c j0) m0 := by
      have heq := capMask_decAt c j0 hcpos m0
      simp only [hbit, ↓reduceIte] at heq
      omega
    obtain ⟨x, hx0, hxsum, hxle⟩ := ih (decAt c j0) hdec
    refine ⟨fun j => if j = j0 then x j + 1 else x j, ?_, ?_, ?_⟩
    · intro j hj
      have hne : j ≠ j0 := fun h => by subst h; simp [hbit] at hj
      simp [hne, hx0 j hj]
    · have hadd : (fun j : Fin B => if j = j0 then x j + 1 else x j) =
          (fun j : Fin B => x j + (if j = j0 then 1 else 0)) := by
        funext j; split <;> omega
      rw [hadd, sumFin_add, hxsum, sumFin_single]
    · intro j
      have hlj := hxle j
      by_cases hj : j = j0
      · subst hj; simp [decAt] at hlj ⊢; omega
      · simp [decAt, hj] at hlj ⊢; exact hlj

theorem hall_flow_2 {B : Nat} (q1 q2 m1 m2 : Nat) (c : Fin B → Nat)
    (h1 : q1 ≤ capMask c m1)
    (h2 : q2 ≤ capMask c m2)
    (h12 : q1 + q2 ≤ capMask c (m1 ||| m2)) :
    ∃ (x1 x2 : Fin B → Nat),
      (∀ j, hasBit m1 j.val = false → x1 j = 0) ∧
      (∀ j, hasBit m2 j.val = false → x2 j = 0) ∧
      sumFin x1 = q1 ∧ sumFin x2 = q2 ∧
      (∀ j, x1 j + x2 j ≤ c j) := by
  induction q1 generalizing c with
  | zero =>
    obtain ⟨x2, hx2b, hx2s, hx2l⟩ := hall_flow_1 q2 m2 c h2
    exact ⟨fun _ => 0, x2, fun _ _ => rfl, hx2b, sumFin_zero, hx2s, fun j => by simpa using hx2l j⟩
  | succ q ih =>
    have hex : ∃ j0 : Fin B, hasBit m1 j0.val = true ∧ c j0 > 0 ∧
        q2 ≤ capMask (decAt c j0) m2 := by
      by_cases htight : q2 = capMask c m2
      · have hdiff := capMask_diff_add c m1 m2
        have hpos : sumFin (fun j : Fin B =>
            if hasBit m1 j.val && !hasBit m2 j.val then c j else 0) > 0 := by omega
        obtain ⟨j0, hj0⟩ := exists_pos_of_sumFin_pos hpos
        cases hb1 : hasBit m1 j0.val <;> cases hb2 : hasBit m2 j0.val
        · simp [hb1, hb2] at hj0
        · simp [hb1, hb2] at hj0
        · have hcpos : c j0 > 0 := by simpa [hb1, hb2] using hj0
          have heq := capMask_decAt c j0 hcpos m2
          simp only [hb2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq
          exact ⟨j0, hb1, hcpos, by omega⟩
        · simp [hb1, hb2] at hj0
      · have hpos : sumFin (fun j : Fin B => if hasBit m1 j.val then c j else 0) > 0 := by
          simpa [capMask] using Nat.lt_of_lt_of_le (Nat.zero_lt_succ q) h1
        obtain ⟨j0, hj0⟩ := exists_pos_of_sumFin_pos hpos
        cases hb1 : hasBit m1 j0.val
        · simp [hb1] at hj0
        · have hcpos : c j0 > 0 := by simpa [hb1] using hj0
          have hle2 := capMask_decAt_le_succ c j0 hcpos m2
          exact ⟨j0, hb1, hcpos, by omega⟩
    obtain ⟨j0, hb1, hcpos, h2'⟩ := hex
    have h1' : q ≤ capMask (decAt c j0) m1 := by
      have heq := capMask_decAt c j0 hcpos m1
      simp only [hb1, ↓reduceIte] at heq; omega
    have h12' : q + q2 ≤ capMask (decAt c j0) (m1 ||| m2) := by
      have heq := capMask_decAt c j0 hcpos (m1 ||| m2)
      rw [hasBit_or, hb1] at heq; simp at heq; omega
    obtain ⟨x1, x2, hx1b, hx2b, hx1s, hx2s, hxle⟩ := ih (decAt c j0) h1' h2' h12'
    refine ⟨fun j => if j = j0 then x1 j + 1 else x1 j, x2, ?_, hx2b, ?_, hx2s, ?_⟩
    · intro j hj
      have hne : j ≠ j0 := fun h => by subst h; simp [hb1] at hj
      simp [hne, hx1b j hj]
    · have hadd : (fun j : Fin B => if j = j0 then x1 j + 1 else x1 j) =
          (fun j : Fin B => x1 j + (if j = j0 then 1 else 0)) := by
        funext j; split <;> omega
      rw [hadd, sumFin_add, hx1s, sumFin_single]
    · intro j
      have hlj := hxle j
      by_cases hj : j = j0
      · subst hj; simp [decAt] at hlj ⊢; omega
      · simp [decAt, hj] at hlj ⊢; exact hlj

/-- Exact 3-supply-node integer network flow / Hall theorem for arbitrary number of bins `B`. -/
theorem hall_flow_3 {B : Nat} (q0 q1 q2 m0 m1 m2 : Nat) (c : Fin B → Nat)
    (h0 : q0 ≤ capMask c m0)
    (h1 : q1 ≤ capMask c m1)
    (h2 : q2 ≤ capMask c m2)
    (h01 : q0 + q1 ≤ capMask c (m0 ||| m1))
    (h02 : q0 + q2 ≤ capMask c (m0 ||| m2))
    (h12 : q1 + q2 ≤ capMask c (m1 ||| m2))
    (h012 : q0 + q1 + q2 ≤ capMask c (m0 ||| m1 ||| m2)) :
    ∃ (x0 x1 x2 : Fin B → Nat),
      (∀ j, hasBit m0 j.val = false → x0 j = 0) ∧
      (∀ j, hasBit m1 j.val = false → x1 j = 0) ∧
      (∀ j, hasBit m2 j.val = false → x2 j = 0) ∧
      sumFin x0 = q0 ∧ sumFin x1 = q1 ∧ sumFin x2 = q2 ∧
      (∀ j, x0 j + x1 j + x2 j ≤ c j) := by
  induction q0 generalizing c with
  | zero =>
    obtain ⟨x1, x2, hx1b, hx2b, hx1s, hx2s, hxle⟩ := hall_flow_2 q1 q2 m1 m2 c h1 h2 h12
    exact ⟨fun _ => 0, x1, x2, fun _ _ => rfl, hx1b, hx2b, sumFin_zero, hx1s, hx2s,
      fun j => by simpa using hxle j⟩
  | succ q ih =>
    have hex : ∃ j0 : Fin B, hasBit m0 j0.val = true ∧ c j0 > 0 ∧
        q1 ≤ capMask (decAt c j0) m1 ∧
        q2 ≤ capMask (decAt c j0) m2 ∧
        q1 + q2 ≤ capMask (decAt c j0) (m1 ||| m2) := by
      by_cases ht12 : q1 + q2 = capMask c (m1 ||| m2)
      · have hdiff := capMask_diff_add c m0 (m1 ||| m2)
        have hassoc : m0 ||| (m1 ||| m2) = m0 ||| m1 ||| m2 := (Nat.or_assoc m0 m1 m2).symm
        rw [hassoc] at hdiff
        have hpos : sumFin (fun j : Fin B =>
            if hasBit m0 j.val && !hasBit (m1 ||| m2) j.val then c j else 0) > 0 := by omega
        obtain ⟨j0, hj0⟩ := exists_pos_of_sumFin_pos hpos
        cases hb0 : hasBit m0 j0.val <;> cases hbu : hasBit (m1 ||| m2) j0.val
        · simp [hb0, hbu] at hj0
        · simp [hb0, hbu] at hj0
        · have hcpos : c j0 > 0 := by simpa [hb0, hbu] using hj0
          have hbu' := hbu
          rw [hasBit_or] at hbu'
          have hb1 : hasBit m1 j0.val = false := by cases h : hasBit m1 j0.val <;> simp_all
          have hb2 : hasBit m2 j0.val = false := by cases h : hasBit m2 j0.val <;> simp_all
          have he1 := capMask_decAt c j0 hcpos m1
          have he2 := capMask_decAt c j0 hcpos m2
          have he12 := capMask_decAt c j0 hcpos (m1 ||| m2)
          simp only [hb1, hb2, hbu, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at he1 he2 he12
          exact ⟨j0, hb0, hcpos, by omega, by omega, by omega⟩
        · simp [hb0, hbu] at hj0
      · by_cases ht1 : q1 = capMask c m1
        · have hnt2 : q2 < capMask c m2 := by
            have hor := capMask_or_le c m1 m2
            omega
          have hdiff := capMask_diff_add c m0 m1
          have hpos : sumFin (fun j : Fin B =>
              if hasBit m0 j.val && !hasBit m1 j.val then c j else 0) > 0 := by omega
          obtain ⟨j0, hj0⟩ := exists_pos_of_sumFin_pos hpos
          cases hb0 : hasBit m0 j0.val <;> cases hb1 : hasBit m1 j0.val
          · simp [hb0, hb1] at hj0
          · simp [hb0, hb1] at hj0
          · have hcpos : c j0 > 0 := by simpa [hb0, hb1] using hj0
            have he1 := capMask_decAt c j0 hcpos m1
            simp only [hb1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at he1
            have hle2 := capMask_decAt_le_succ c j0 hcpos m2
            have hle12 := capMask_decAt_le_succ c j0 hcpos (m1 ||| m2)
            exact ⟨j0, hb0, hcpos, by omega, by omega, by omega⟩
          · simp [hb0, hb1] at hj0
        · by_cases ht2 : q2 = capMask c m2
          · have hdiff := capMask_diff_add c m0 m2
            have hpos : sumFin (fun j : Fin B =>
                if hasBit m0 j.val && !hasBit m2 j.val then c j else 0) > 0 := by omega
            obtain ⟨j0, hj0⟩ := exists_pos_of_sumFin_pos hpos
            cases hb0 : hasBit m0 j0.val <;> cases hb2 : hasBit m2 j0.val
            · simp [hb0, hb2] at hj0
            · simp [hb0, hb2] at hj0
            · have hcpos : c j0 > 0 := by simpa [hb0, hb2] using hj0
              have he2 := capMask_decAt c j0 hcpos m2
              simp only [hb2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at he2
              have hle1 := capMask_decAt_le_succ c j0 hcpos m1
              have hle12 := capMask_decAt_le_succ c j0 hcpos (m1 ||| m2)
              exact ⟨j0, hb0, hcpos, by omega, by omega, by omega⟩
            · simp [hb0, hb2] at hj0
          · have hpos : sumFin (fun j : Fin B => if hasBit m0 j.val then c j else 0) > 0 := by
              simpa [capMask] using Nat.lt_of_lt_of_le (Nat.zero_lt_succ q) h0
            obtain ⟨j0, hj0⟩ := exists_pos_of_sumFin_pos hpos
            cases hb0 : hasBit m0 j0.val
            · simp [hb0] at hj0
            · have hcpos : c j0 > 0 := by simpa [hb0] using hj0
              have hle1 := capMask_decAt_le_succ c j0 hcpos m1
              have hle2 := capMask_decAt_le_succ c j0 hcpos m2
              have hle12 := capMask_decAt_le_succ c j0 hcpos (m1 ||| m2)
              exact ⟨j0, hb0, hcpos, by omega, by omega, by omega⟩
    obtain ⟨j0, hb0, hcpos, h1', h2', h12'⟩ := hex
    have h0' : q ≤ capMask (decAt c j0) m0 := by
      have he := capMask_decAt c j0 hcpos m0; simp [hb0] at he; omega
    have h01' : q + q1 ≤ capMask (decAt c j0) (m0 ||| m1) := by
      have he := capMask_decAt c j0 hcpos (m0 ||| m1); rw [hasBit_or, hb0] at he; simp at he; omega
    have h02' : q + q2 ≤ capMask (decAt c j0) (m0 ||| m2) := by
      have he := capMask_decAt c j0 hcpos (m0 ||| m2); rw [hasBit_or, hb0] at he; simp at he; omega
    have h012' : q + q1 + q2 ≤ capMask (decAt c j0) (m0 ||| m1 ||| m2) := by
      have he := capMask_decAt c j0 hcpos (m0 ||| m1 ||| m2)
      rw [hasBit_or, hasBit_or, hb0] at he; simp at he; omega
    obtain ⟨x0, x1, x2, hx0b, hx1b, hx2b, hx0s, hx1s, hx2s, hxle⟩ :=
      ih (decAt c j0) h0' h1' h2' h01' h02' h12' h012'
    refine ⟨fun j => if j = j0 then x0 j + 1 else x0 j, x1, x2, ?_, hx1b, hx2b, ?_, hx1s, hx2s, ?_⟩
    · intro j hj
      have hne : j ≠ j0 := fun h => by subst h; simp [hb0] at hj
      simp [hne, hx0b j hj]
    · have hadd : (fun j : Fin B => if j = j0 then x0 j + 1 else x0 j) =
          (fun j : Fin B => x0 j + (if j = j0 then 1 else 0)) := by
        funext j; split <;> omega
      rw [hadd, sumFin_add, hx0s, sumFin_single]
    · intro j
      have hlj := hxle j
      by_cases hj : j = j0
      · subst hj; simp [decAt] at hlj ⊢; omega
      · simp [decAt, hj] at hlj ⊢; exact hlj

end IntegerHall

/-! ### 4. Good-Triple Decomposition and Polytope Avoidance Lemma -/

section GoodTriple

structure GoodTriple {α : Type} (H : List α → Prop) (k : Nat) where
  A1 : List α
  A2 : List α
  A3 : List α
  h1 : H A1
  h2 : H A2
  h3 : H A3
  disj3 : ∀ x, x ∈ A1 → x ∈ A2 → x ∉ A3

def GoodTriple.P0 {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat} (g : GoodTriple H k) :
    List α := interL g.A1 g.A2
def GoodTriple.P1 {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat} (g : GoodTriple H k) :
    List α := interL g.A1 g.A3
def GoodTriple.P2 {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat} (g : GoodTriple H k) :
    List α := interL g.A2 g.A3
def GoodTriple.Q0 {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat} (g : GoodTriple H k) :
    List α := diffL g.A3 (unionL g.A1 g.A2)
def GoodTriple.Q1 {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat} (g : GoodTriple H k) :
    List α := diffL g.A2 (unionL g.A1 g.A3)
def GoodTriple.Q2 {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat} (g : GoodTriple H k) :
    List α := diffL g.A1 (unionL g.A2 g.A3)

theorem GoodTriple.P0_nodup {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
    (hu : IsKUniform H k) (g : GoodTriple H k) : g.P0.Nodup := nodup_interL (hu g.A1 g.h1).1
theorem GoodTriple.P1_nodup {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
    (hu : IsKUniform H k) (g : GoodTriple H k) : g.P1.Nodup := nodup_interL (hu g.A1 g.h1).1
theorem GoodTriple.P2_nodup {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
    (hu : IsKUniform H k) (g : GoodTriple H k) : g.P2.Nodup := nodup_interL (hu g.A2 g.h2).1
theorem GoodTriple.Q0_nodup {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
    (hu : IsKUniform H k) (g : GoodTriple H k) : g.Q0.Nodup := nodup_diffL (hu g.A3 g.h3).1
theorem GoodTriple.Q1_nodup {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
    (hu : IsKUniform H k) (g : GoodTriple H k) : g.Q1.Nodup := nodup_diffL (hu g.A2 g.h2).1
theorem GoodTriple.Q2_nodup {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
    (hu : IsKUniform H k) (g : GoodTriple H k) : g.Q2.Nodup := nodup_diffL (hu g.A1 g.h1).1

theorem GoodTriple.len_P0_add_P1_add_Q2 {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
    (hu : IsKUniform H k) (g : GoodTriple H k) :
    g.P0.length + g.P1.length + g.Q2.length = k := by
  have hnd1 := (hu g.A1 g.h1).1
  have hlen1 := (hu g.A1 g.h1).2
  have hPdisj : ∀ x, x ∈ g.P0 → x ∉ g.P1 := by
    intro x h0 h1
    exact g.disj3 x (mem_interL.mp h0).1 (mem_interL.mp h0).2 (mem_interL.mp h1).2
  have hPQdisj : ∀ x, x ∈ g.P0 ++ g.P1 → x ∉ g.Q2 := by
    intro x hp hq
    rw [GoodTriple.Q2, mem_diffL, mem_unionL] at hq
    rw [List.mem_append] at hp
    rcases hp with h0 | h1
    · exact hq.2 (Or.inl (mem_interL.mp h0).2)
    · exact hq.2 (Or.inr (mem_interL.mp h1).2)
  have hall_nd : ((g.P0 ++ g.P1) ++ g.Q2).Nodup :=
    nodup_append_of_disjoint (nodup_append_of_disjoint (g.P0_nodup hu) (g.P1_nodup hu) hPdisj)
      (g.Q2_nodup hu) hPQdisj
  have hiff : ∀ x, x ∈ (g.P0 ++ g.P1) ++ g.Q2 ↔ x ∈ g.A1 := by
    intro x
    simp only [List.mem_append, GoodTriple.P0, GoodTriple.P1, GoodTriple.Q2,
      mem_interL, mem_diffL, mem_unionL]
    by_cases h1 : x ∈ g.A1 <;> by_cases h2 : x ∈ g.A2 <;> by_cases h3 : x ∈ g.A3 <;> simp [h1, h2, h3]
  have heq := length_eq_of_nodup_iff hall_nd hnd1 hiff
  simp only [List.length_append, hlen1] at heq
  exact heq

theorem GoodTriple.len_P0_add_P2_add_Q1 {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
    (hu : IsKUniform H k) (g : GoodTriple H k) :
    g.P0.length + g.P2.length + g.Q1.length = k := by
  have hnd2 := (hu g.A2 g.h2).1
  have hlen2 := (hu g.A2 g.h2).2
  have hPdisj : ∀ x, x ∈ g.P0 → x ∉ g.P2 := by
    intro x h0 h2
    exact g.disj3 x (mem_interL.mp h0).1 (mem_interL.mp h0).2 (mem_interL.mp h2).2
  have hPQdisj : ∀ x, x ∈ g.P0 ++ g.P2 → x ∉ g.Q1 := by
    intro x hp hq
    rw [GoodTriple.Q1, mem_diffL, mem_unionL] at hq
    rw [List.mem_append] at hp
    rcases hp with h0 | h2
    · exact hq.2 (Or.inl (mem_interL.mp h0).1)
    · exact hq.2 (Or.inr (mem_interL.mp h2).2)
  have hall_nd : ((g.P0 ++ g.P2) ++ g.Q1).Nodup :=
    nodup_append_of_disjoint (nodup_append_of_disjoint (g.P0_nodup hu) (g.P2_nodup hu) hPdisj)
      (g.Q1_nodup hu) hPQdisj
  have hiff : ∀ x, x ∈ (g.P0 ++ g.P2) ++ g.Q1 ↔ x ∈ g.A2 := by
    intro x
    simp only [List.mem_append, GoodTriple.P0, GoodTriple.P2, GoodTriple.Q1,
      mem_interL, mem_diffL, mem_unionL]
    by_cases h1 : x ∈ g.A1 <;> by_cases h2 : x ∈ g.A2 <;> by_cases h3 : x ∈ g.A3 <;> simp [h1, h2, h3]
  have heq := length_eq_of_nodup_iff hall_nd hnd2 hiff
  simp only [List.length_append, hlen2] at heq
  exact heq

theorem GoodTriple.len_P1_add_P2_add_Q0 {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
    (hu : IsKUniform H k) (g : GoodTriple H k) :
    g.P1.length + g.P2.length + g.Q0.length = k := by
  have hnd3 := (hu g.A3 g.h3).1
  have hlen3 := (hu g.A3 g.h3).2
  have hPdisj : ∀ x, x ∈ g.P1 → x ∉ g.P2 := by
    intro x h1 h2
    exact g.disj3 x (mem_interL.mp h1).1 (mem_interL.mp h2).1 (mem_interL.mp h1).2
  have hPQdisj : ∀ x, x ∈ g.P1 ++ g.P2 → x ∉ g.Q0 := by
    intro x hp hq
    rw [GoodTriple.Q0, mem_diffL, mem_unionL] at hq
    rw [List.mem_append] at hp
    rcases hp with h1 | h2
    · exact hq.2 (Or.inl (mem_interL.mp h1).1)
    · exact hq.2 (Or.inr (mem_interL.mp h2).1)
  have hall_nd : ((g.P1 ++ g.P2) ++ g.Q0).Nodup :=
    nodup_append_of_disjoint (nodup_append_of_disjoint (g.P1_nodup hu) (g.P2_nodup hu) hPdisj)
      (g.Q0_nodup hu) hPQdisj
  have hiff : ∀ x, x ∈ (g.P1 ++ g.P2) ++ g.Q0 ↔ x ∈ g.A3 := by
    intro x
    simp only [List.mem_append, GoodTriple.P1, GoodTriple.P2, GoodTriple.Q0,
      mem_interL, mem_diffL, mem_unionL]
    by_cases h1 : x ∈ g.A1 <;> by_cases h2 : x ∈ g.A2 <;> by_cases h3 : x ∈ g.A3 <;> simp [h1, h2, h3]
  have heq := length_eq_of_nodup_iff hall_nd hnd3 hiff
  simp only [List.length_append, hlen3] at heq
  exact heq

theorem GoodTriple.classify_2transversal {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
    (g : GoodTriple H k) {u v : α}
    (h1 : u ∈ g.A1 ∨ v ∈ g.A1)
    (h2 : u ∈ g.A2 ∨ v ∈ g.A2)
    (h3 : u ∈ g.A3 ∨ v ∈ g.A3) :
    (u ∈ g.P0 ∧ (v ∈ g.P1 ∨ v ∈ g.P2 ∨ v ∈ g.Q0)) ∨
    (v ∈ g.P0 ∧ (u ∈ g.P1 ∨ u ∈ g.P2 ∨ u ∈ g.Q0)) ∨
    (u ∈ g.P1 ∧ (v ∈ g.P2 ∨ v ∈ g.Q1)) ∨
    (v ∈ g.P1 ∧ (u ∈ g.P2 ∨ u ∈ g.Q1)) ∨
    (u ∈ g.P2 ∧ v ∈ g.Q2) ∨
    (v ∈ g.P2 ∧ u ∈ g.Q2) := by
  have hd_u := fun a b c => g.disj3 u a b c
  have hd_v := fun a b c => g.disj3 v a b c
  simp only [GoodTriple.P0, GoodTriple.P1, GoodTriple.P2, GoodTriple.Q0, GoodTriple.Q1, GoodTriple.Q2,
    mem_interL, mem_diffL, mem_unionL]
  by_cases hu1 : u ∈ g.A1 <;> by_cases hu2 : u ∈ g.A2 <;> by_cases hu3 : u ∈ g.A3 <;>
  by_cases hv1 : v ∈ g.A1 <;> by_cases hv2 : v ∈ g.A2 <;> by_cases hv3 : v ∈ g.A3 <;>
  simp_all

def divCeil (a b : Nat) : Nat := (a + b - 1) / b

theorem le_divCeil_mul {a b : Nat} (hb : b > 0) : a ≤ divCeil a b * b := by
  simp only [divCeil]
  have h := Nat.div_add_mod (a + b - 1) b
  have hm := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm]
  omega

theorem divCeil_mul_lt {a b : Nat} (hb : b > 0) : divCeil a b * b < a + b := by
  simp only [divCeil]
  have h := Nat.div_add_mod (a + b - 1) b
  rw [Nat.mul_comm]
  omega

theorem divCeil_le_of_le_mul {a b c : Nat} (hb : b > 0) (hle : a ≤ c * b) : divCeil a b ≤ c := by
  simp only [divCeil]
  have hlt : a + b - 1 < (c + 1) * b := by
    have : (c + 1) * b = c * b + b := Nat.succ_mul c b
    omega
  have hd : (a + b - 1) / b < c + 1 := (Nat.div_lt_iff_lt_mul hb).mpr hlt
  omega

theorem polytope_good_triple {α : Type} [DecidableEq α] {H : List α → Prop} {k S A gn gd : Nat}
    (hAS : A < S) (hgd : gd > 0) (hg : gn ≤ gd)
    (hu : IsKUniform H k) (havoid : Avoidable H (A * k / S + 2))
    {A1 A2 : List α} (h1 : H A1) (h2 : H A2)
    (hX : (interL A1 A2).length * S ≤ A * k) :
    ∃ g : GoodTriple H k, g.A1 = A1 ∧ g.A2 = A2 ∧
      (gd - gn) * (g.P0.length * S) + gd * (g.P1.length * S) ≤ (gd * S - gn * A) * k ∧
      gn * (g.P0.length * S) + gd * (g.P2.length * S) ≤ (gd * S - (gd - gn) * A) * k ∧
      g.P0.length * S + g.P1.length * S + g.P2.length * S ≤ (2 * S - A) * k := by
  have hS : S > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) hAS
  have hgdS : gd * S > 0 := Nat.mul_pos hgd hS
  let X := (interL A1 A2).length
  let rem := A * k - X * S
  let u1 := divCeil (gn * rem) (gd * S)
  let u2 := divCeil ((gd - gn) * rem) (gd * S)
  have hXle : X ≤ k := by
    have h := length_interL_add_diffL A1 A2
    have h1l := (hu A1 h1).2
    omega
  have hdiff1 : (diffL A1 A2).length = k - X := by
    have h := length_interL_add_diffL A1 A2
    have h1l := (hu A1 h1).2
    omega
  have hdiff2 : (diffL A2 A1).length = k - X := by
    have h := length_interL_add_diffL A2 A1
    have h2l := (hu A2 h2).2
    have hc := length_interL_comm (hu A1 h1).1 (hu A2 h2).1
    omega
  have hu1_le : u1 ≤ k - X := by
    apply divCeil_le_of_le_mul hgdS
    have h1a : gn * rem ≤ gd * rem := Nat.mul_le_mul_right rem hg
    have h2a : rem ≤ (k - X) * S := by
      have hAk : A * k ≤ k * S := by
        rw [Nat.mul_comm k S]
        exact Nat.mul_le_mul_right k (Nat.le_of_lt hAS)
      have hsub : (k - X) * S = k * S - X * S := Nat.mul_sub_right_distrib k X S
      omega
    have h3a : gd * rem ≤ gd * ((k - X) * S) := Nat.mul_le_mul_left gd h2a
    have h4a : gd * ((k - X) * S) = (k - X) * (gd * S) := by
      rw [← Nat.mul_assoc, Nat.mul_comm gd (k - X), Nat.mul_assoc]
    omega
  have hu2_le : u2 ≤ k - X := by
    apply divCeil_le_of_le_mul hgdS
    have h1a : (gd - gn) * rem ≤ gd * rem := Nat.mul_le_mul_right rem (Nat.sub_le gd gn)
    have h2a : rem ≤ (k - X) * S := by
      have hAk : A * k ≤ k * S := by
        rw [Nat.mul_comm k S]
        exact Nat.mul_le_mul_right k (Nat.le_of_lt hAS)
      have hsub : (k - X) * S = k * S - X * S := Nat.mul_sub_right_distrib k X S
      omega
    have h3a : gd * rem ≤ gd * ((k - X) * S) := Nat.mul_le_mul_left gd h2a
    have h4a : gd * ((k - X) * S) = (k - X) * (gd * S) := by
      rw [← Nat.mul_assoc, Nat.mul_comm gd (k - X), Nat.mul_assoc]
    omega
  obtain ⟨U1, hU1nd, hU1len, hU1sub⟩ :=
    exists_subset_of_length (nodup_diffL (hu A1 h1).1) (by rw [hdiff1]; exact hu1_le)
  obtain ⟨U2, hU2nd, hU2len, hU2sub⟩ :=
    exists_subset_of_length (nodup_diffL (hu A2 h2).1) (by rw [hdiff2]; exact hu2_le)
  let B := unionL (interL A1 A2) (unionL U1 U2)
  have hBnd : B.Nodup := nodup_unionL (nodup_interL (hu A1 h1).1) (nodup_unionL hU1nd hU2nd)
  have hBlen : B.length ≤ A * k / S + 2 := by
    have h1b := length_unionL_le (interL A1 A2) (unionL U1 U2)
    have h2b := length_unionL_le U1 U2
    have htot : (X + u1 + u2) * (gd * S) < (A * k / S + 3) * (gd * S) := by
      have hu1lt : u1 * (gd * S) < gn * rem + gd * S := divCeil_mul_lt hgdS
      have hu2lt : u2 * (gd * S) < (gd - gn) * rem + gd * S := divCeil_mul_lt hgdS
      have hsum_g : gn * rem + (gd - gn) * rem = gd * rem := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hg]
      have hrem_eq : X * (gd * S) + gd * rem = gd * (A * k) := by
        have h1e : X * (gd * S) = gd * (X * S) := by
          rw [← Nat.mul_assoc, Nat.mul_comm X gd, Nat.mul_assoc]
        rw [h1e, ← Nat.mul_add, Nat.add_sub_of_le hX]
      have hdiv : A * k < (A * k / S + 1) * S := by
        have hd := Nat.div_add_mod (A * k) S
        have hm := Nat.mod_lt (A * k) hS
        have hsm : (A * k / S + 1) * S = S * (A * k / S) + S := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      have hdiv_gd : gd * (A * k) < gd * ((A * k / S + 1) * S) :=
        Nat.mul_lt_mul_of_pos_left hdiv hgd
      have hrhs : (A * k / S + 3) * (gd * S) = gd * ((A * k / S + 1) * S) + 2 * (gd * S) := by
        have h1r : (A * k / S + 3) * (gd * S) = (A * k / S + 1) * (gd * S) + 2 * (gd * S) := by
          rw [← Nat.add_mul]
        have h2r : (A * k / S + 1) * (gd * S) = gd * ((A * k / S + 1) * S) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (A * k / S + 1) gd, Nat.mul_assoc]
        rw [h1r, h2r]
      have hlhs : (X + u1 + u2) * (gd * S) = X * (gd * S) + u1 * (gd * S) + u2 * (gd * S) := by
        simp [Nat.add_mul]
      have h2m : 2 * (gd * S) = gd * S + gd * S := Nat.two_mul _
      omega
    have hlt3 : X + u1 + u2 < A * k / S + 3 := Nat.lt_of_mul_lt_mul_right htot
    have hBle : B.length ≤ X + u1 + u2 := by
      change (unionL (interL A1 A2) (unionL U1 U2)).length ≤ (interL A1 A2).length + u1 + u2
      omega
    omega
  obtain ⟨A3, h3, hA3miss⟩ := havoid B hBnd hBlen
  have hdisj3 : ∀ x, x ∈ A1 → x ∈ A2 → x ∉ A3 := by
    intro x hx1 hx2 hx3
    apply hA3miss x _ hx3
    exact mem_unionL.mpr (Or.inl (mem_interL.mpr ⟨hx1, hx2⟩))
  let g : GoodTriple H k := ⟨A1, A2, A3, h1, h2, h3, hdisj3⟩
  have hP1le : g.P1.length ≤ k - X - u1 := by
    have hsub : ∀ x, x ∈ g.P1 → x ∈ diffL (diffL A1 A2) U1 := by
      intro x hx
      have ⟨hx1, hx3⟩ := mem_interL.mp hx
      have hx2 : x ∉ A2 := fun h => hdisj3 x hx1 h hx3
      have hxU1 : x ∉ U1 := fun h => hA3miss x (mem_unionL.mpr (Or.inr (mem_unionL.mpr (Or.inl h)))) hx3
      exact mem_diffL.mpr ⟨mem_diffL.mpr ⟨hx1, hx2⟩, hxU1⟩
    have hle := length_sublist_le_of_nodup (g.P1_nodup hu) hsub
    have hdu := length_interL_add_diffL (diffL A1 A2) U1
    have hiU1 : (interL (diffL A1 A2) U1).length = u1 := by
      rw [← hU1len]
      apply length_eq_of_nodup_iff (nodup_interL (nodup_diffL (hu A1 h1).1)) hU1nd
      intro x; simp only [mem_interL]
      exact ⟨And.right, fun h => ⟨hU1sub x h, h⟩⟩
    omega
  have hP2le : g.P2.length ≤ k - X - u2 := by
    have hsub : ∀ x, x ∈ g.P2 → x ∈ diffL (diffL A2 A1) U2 := by
      intro x hx
      have ⟨hx2, hx3⟩ := mem_interL.mp hx
      have hx1 : x ∉ A1 := fun h => hdisj3 x h hx2 hx3
      have hxU2 : x ∉ U2 := fun h => hA3miss x (mem_unionL.mpr (Or.inr (mem_unionL.mpr (Or.inr h)))) hx3
      exact mem_diffL.mpr ⟨mem_diffL.mpr ⟨hx2, hx1⟩, hxU2⟩
    have hle := length_sublist_le_of_nodup (g.P2_nodup hu) hsub
    have hdu := length_interL_add_diffL (diffL A2 A1) U2
    have hiU2 : (interL (diffL A2 A1) U2).length = u2 := by
      rw [← hU2len]
      apply length_eq_of_nodup_iff (nodup_interL (nodup_diffL (hu A2 h2).1)) hU2nd
      intro x; simp only [mem_interL]
      exact ⟨And.right, fun h => ⟨hU2sub x h, h⟩⟩
    omega
  have hb_ineq : (gd - gn) * (X * S) + gd * (g.P1.length * S) ≤ (gd * S - gn * A) * k := by
    have hu1_ge : gn * rem ≤ u1 * (gd * S) := le_divCeil_mul hgdS
    have h1a : (g.P1.length + u1) * (gd * S) ≤ (k - X) * (gd * S) :=
      Nat.mul_le_mul_right (gd * S) (by omega)
    have h2a : gd * (g.P1.length * S) + u1 * (gd * S) ≤ gd * (k * S) - gd * (X * S) := by
      have e1 : (g.P1.length + u1) * (gd * S) = gd * (g.P1.length * S) + u1 * (gd * S) := by
        rw [Nat.add_mul]; congr 1
        rw [← Nat.mul_assoc, Nat.mul_comm g.P1.length gd, Nat.mul_assoc]
      have e2 : (k - X) * (gd * S) = gd * (k * S) - gd * (X * S) := by
        rw [Nat.mul_sub_right_distrib, Nat.mul_left_comm k gd S, Nat.mul_left_comm X gd S]
      omega
    have h3a : gd * (X * S) = (gd - gn) * (X * S) + gn * (X * S) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hg]
    have h4a : gn * rem + gn * (X * S) = gn * (A * k) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hX]
    have h5a : (gd * S - gn * A) * k = gd * (k * S) - gn * (A * k) := by
      rw [Nat.mul_sub_right_distrib]
      have e1 : gd * S * k = gd * (k * S) := by rw [Nat.mul_assoc, Nat.mul_comm S k]
      have e2 : gn * A * k = gn * (A * k) := Nat.mul_assoc gn A k
      rw [e1, e2]
    have h6a : gn * (A * k) ≤ gd * (k * S) := by
      have : A * k ≤ k * S := by rw [Nat.mul_comm k S]; exact Nat.mul_le_mul_right k (Nat.le_of_lt hAS)
      exact Nat.mul_le_mul hg this
    have h7a : gd * (X * S) ≤ gd * (k * S) :=
      Nat.mul_le_mul_left gd (Nat.mul_le_mul_right S hXle)
    omega
  have hc_ineq : gn * (X * S) + gd * (g.P2.length * S) ≤ (gd * S - (gd - gn) * A) * k := by
    have hu2_ge : (gd - gn) * rem ≤ u2 * (gd * S) := le_divCeil_mul hgdS
    have h1a : (g.P2.length + u2) * (gd * S) ≤ (k - X) * (gd * S) :=
      Nat.mul_le_mul_right (gd * S) (by omega)
    have h2a : gd * (g.P2.length * S) + u2 * (gd * S) ≤ gd * (k * S) - gd * (X * S) := by
      have e1 : (g.P2.length + u2) * (gd * S) = gd * (g.P2.length * S) + u2 * (gd * S) := by
        rw [Nat.add_mul]; congr 1
        rw [← Nat.mul_assoc, Nat.mul_comm g.P2.length gd, Nat.mul_assoc]
      have e2 : (k - X) * (gd * S) = gd * (k * S) - gd * (X * S) := by
        rw [Nat.mul_sub_right_distrib, Nat.mul_left_comm k gd S, Nat.mul_left_comm X gd S]
      omega
    have h3a : gd * (X * S) = gn * (X * S) + (gd - gn) * (X * S) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hg]
    have h4a : (gd - gn) * rem + (gd - gn) * (X * S) = (gd - gn) * (A * k) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hX]
    have h5a : (gd * S - (gd - gn) * A) * k = gd * (k * S) - (gd - gn) * (A * k) := by
      rw [Nat.mul_sub_right_distrib]
      have e1 : gd * S * k = gd * (k * S) := by rw [Nat.mul_assoc, Nat.mul_comm S k]
      have e2 : (gd - gn) * A * k = (gd - gn) * (A * k) := Nat.mul_assoc (gd - gn) A k
      rw [e1, e2]
    have h6a : (gd - gn) * (A * k) ≤ gd * (k * S) := by
      have : A * k ≤ k * S := by rw [Nat.mul_comm k S]; exact Nat.mul_le_mul_right k (Nat.le_of_lt hAS)
      exact Nat.mul_le_mul (Nat.sub_le gd gn) this
    have h7a : gd * (X * S) ≤ gd * (k * S) :=
      Nat.mul_le_mul_left gd (Nat.mul_le_mul_right S hXle)
    omega
  have hsum_ineq : X * S + g.P1.length * S + g.P2.length * S ≤ (2 * S - A) * k := by
    have hmul : gd * (X * S + g.P1.length * S + g.P2.length * S) ≤ gd * ((2 * S - A) * k) := by
      have hl : gd * (X * S + g.P1.length * S + g.P2.length * S) =
          ((gd - gn) * (X * S) + gd * (g.P1.length * S)) +
          (gn * (X * S) + gd * (g.P2.length * S)) := by
        have h1l : (gd - gn) * (X * S) + gn * (X * S) = gd * (X * S) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hg]
        simp only [Nat.mul_add]; omega
      have hr : (gd * S - gn * A) * k + (gd * S - (gd - gn) * A) * k = gd * ((2 * S - A) * k) := by
        have hgnA : gn * A ≤ gd * S := Nat.mul_le_mul hg (Nat.le_of_lt hAS)
        have hdnA : (gd - gn) * A ≤ gd * S := Nat.mul_le_mul (Nat.sub_le gd gn) (Nat.le_of_lt hAS)
        rw [← Nat.add_mul]
        have hsub : (gd * S - gn * A) + (gd * S - (gd - gn) * A) = gd * (2 * S - A) := by
          have hs1 : gn * A + (gd - gn) * A = gd * A := by
            rw [← Nat.add_mul, Nat.add_sub_of_le hg]
          have hs2 : gd * (2 * S - A) = gd * (2 * S) - gd * A := Nat.mul_sub_left_distrib gd (2 * S) A
          have hs3 : gd * (2 * S) = gd * S + gd * S := by
            rw [Nat.two_mul, Nat.mul_add]
          omega
        rw [hsub, Nat.mul_assoc]
      omega
    exact Nat.le_of_mul_le_mul_left hmul hgd
  exact ⟨g, rfl, rfl, hb_ineq, hc_ineq, hsum_ineq⟩

end GoodTriple

/-! ### 5. Exact Trilinear 8-Corner Convexity (Pure `Nat` Arithmetic) -/

section Trilinear

theorem interp1D {x0 x1 x k S : Nat} (hlo : x0 * k ≤ x * S) (hhi : x * S ≤ x1 * k) :
    ∃ w0 w1 : Nat, w0 + w1 > 0 ∧
      w0 * (x0 * k) + w1 * (x1 * k) = (w0 + w1) * (x * S) := by
  by_cases heq : x0 * k = x1 * k
  · refine ⟨1, 0, by omega, ?_⟩
    simp; omega
  · refine ⟨x1 * k - x * S, x * S - x0 * k, by omega, ?_⟩
    have hsum : (x1 * k - x * S) + (x * S - x0 * k) = x1 * k - x0 * k := by omega
    rw [hsum]
    have h1 : (x1 * k - x * S) * (x0 * k) + (x * S) * (x0 * k) = (x1 * k) * (x0 * k) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hhi]
    have h2 : (x * S - x0 * k) * (x1 * k) + (x0 * k) * (x1 * k) = (x * S) * (x1 * k) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hlo]
    have h3 : (x1 * k - x0 * k) * (x * S) + (x0 * k) * (x * S) = (x1 * k) * (x * S) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_trans hlo hhi)]
    have hc1 : (x1 * k) * (x0 * k) = (x0 * k) * (x1 * k) := Nat.mul_comm _ _
    have hc2 : (x * S) * (x0 * k) = (x0 * k) * (x * S) := Nat.mul_comm _ _
    have hc3 : (x * S) * (x1 * k) = (x1 * k) * (x * S) := Nat.mul_comm _ _
    omega

def cornerX (x0 x1 : Nat) (v : Fin 8) : Nat := if v.val / 4 == 0 then x0 else x1
def cornerB (b0 b1 : Nat) (v : Fin 8) : Nat := if (v.val / 2) % 2 == 0 then b0 else b1
def cornerC (c0 c1 : Nat) (v : Fin 8) : Nat := if v.val % 2 == 0 then c0 else c1

def cornerMass (x0 x1 b0 b1 c0 c1 S : Nat) (v : Fin 8) (a : Fin 6) : Nat :=
  let xv := cornerX x0 x1 v
  let bv := cornerB b0 b1 v
  let cv := cornerC c0 c1 v
  match a.val with
  | 0 => xv
  | 1 => bv
  | 2 => cv
  | 3 => S - (bv + cv)
  | 4 => S - (xv + cv)
  | _ => S - (xv + bv)

private theorem sumFin8_eq (f : Fin 8 → Nat) :
    sumFin f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
      f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ := by
  simp only [sumFin, Fin.succ, Nat.reduceAdd]
  omega

private theorem factor8 (a0 a1 b0 b1 c0 c1 : Nat) :
    a0 * b0 * c0 + a0 * b0 * c1 + a0 * b1 * c0 + a0 * b1 * c1 +
    a1 * b0 * c0 + a1 * b0 * c1 + a1 * b1 * c0 + a1 * b1 * c1 =
    (a0 + a1) * (b0 + b1) * (c0 + c1) := by
  simp only [Nat.add_mul, Nat.mul_add]
  omega

theorem trilinear_8corner {x0 x1 b0 b1 c0 c1 x b c k S : Nat}
    (hx0 : x0 * k ≤ x * S) (hx1 : x * S ≤ x1 * k)
    (hb0 : b0 * k ≤ b * S) (hb1 : b * S ≤ b1 * k)
    (hc0 : c0 * k ≤ c * S) (hc1 : c * S ≤ c1 * k) :
    ∃ (lam : Fin 8 → Nat),
      sumFin lam > 0 ∧
      sumFin (fun v => lam v * cornerX x0 x1 v) * k = sumFin lam * (x * S) ∧
      sumFin (fun v => lam v * cornerB b0 b1 v) * k = sumFin lam * (b * S) ∧
      sumFin (fun v => lam v * cornerC c0 c1 v) * k = sumFin lam * (c * S) ∧
      sumFin lam * ((k - (b + c)) * S) ≤
        sumFin (fun v => lam v * (S - (cornerB b0 b1 v + cornerC c0 c1 v))) * k ∧
      sumFin lam * ((k - (x + c)) * S) ≤
        sumFin (fun v => lam v * (S - (cornerX x0 x1 v + cornerC c0 c1 v))) * k ∧
      sumFin lam * ((k - (x + b)) * S) ≤
        sumFin (fun v => lam v * (S - (cornerX x0 x1 v + cornerB b0 b1 v))) * k := by
  obtain ⟨wx0, wx1, hwx, hxeq⟩ := interp1D hx0 hx1
  obtain ⟨wb0, wb1, hwb, hbeq⟩ := interp1D hb0 hb1
  obtain ⟨wc0, wc1, hwc, hceq⟩ := interp1D hc0 hc1
  let lam : Fin 8 → Nat := fun v =>
    (if v.val / 4 == 0 then wx0 else wx1) *
    (if (v.val / 2) % 2 == 0 then wb0 else wb1) *
    (if v.val % 2 == 0 then wc0 else wc1)
  have hQ : sumFin lam = (wx0 + wx1) * (wb0 + wb1) * (wc0 + wc1) := by
    rw [sumFin8_eq]
    simpa [lam] using factor8 wx0 wx1 wb0 wb1 wc0 wc1
  have hQpos : sumFin lam > 0 := by
    rw [hQ]
    exact Nat.mul_pos (Nat.mul_pos hwx hwb) hwc
  have hEx : sumFin (fun v => lam v * cornerX x0 x1 v) * k = sumFin lam * (x * S) := by
    have hfac : sumFin (fun v => lam v * cornerX x0 x1 v) =
        (wx0 * x0 + wx1 * x1) * (wb0 + wb1) * (wc0 + wc1) := by
      rw [sumFin8_eq]
      have c1 : ∀ p q r s : Nat, p * q * r * s = (p * s) * q * r := by
        intro p q r s
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have h8 := factor8 (wx0 * x0) (wx1 * x1) wb0 wb1 wc0 wc1
      dsimp only [lam, cornerX]
      simp only [Nat.reduceDiv, Nat.reduceMod, beq_iff_eq, ↓reduceIte,
        show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, c1]
      exact h8
    rw [hfac, hQ]
    have hmul : (wx0 * x0 + wx1 * x1) * k = (wx0 + wx1) * (x * S) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; exact hxeq
    calc (wx0 * x0 + wx1 * x1) * (wb0 + wb1) * (wc0 + wc1) * k
        = ((wx0 * x0 + wx1 * x1) * k) * (wb0 + wb1) * (wc0 + wc1) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = ((wx0 + wx1) * (x * S)) * (wb0 + wb1) * (wc0 + wc1) := by rw [hmul]
      _ = (wx0 + wx1) * (wb0 + wb1) * (wc0 + wc1) * (x * S) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hEb : sumFin (fun v => lam v * cornerB b0 b1 v) * k = sumFin lam * (b * S) := by
    have hfac : sumFin (fun v => lam v * cornerB b0 b1 v) =
        (wx0 + wx1) * (wb0 * b0 + wb1 * b1) * (wc0 + wc1) := by
      rw [sumFin8_eq]
      have c1 : ∀ p q r s : Nat, p * q * r * s = p * (q * s) * r := by
        intro p q r s
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have h8 := factor8 wx0 wx1 (wb0 * b0) (wb1 * b1) wc0 wc1
      dsimp only [lam, cornerB]
      simp only [Nat.reduceDiv, Nat.reduceMod, beq_iff_eq, ↓reduceIte,
        show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, c1]
      exact h8
    rw [hfac, hQ]
    have hmul : (wb0 * b0 + wb1 * b1) * k = (wb0 + wb1) * (b * S) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; exact hbeq
    calc (wx0 + wx1) * (wb0 * b0 + wb1 * b1) * (wc0 + wc1) * k
        = (wx0 + wx1) * ((wb0 * b0 + wb1 * b1) * k) * (wc0 + wc1) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = (wx0 + wx1) * ((wb0 + wb1) * (b * S)) * (wc0 + wc1) := by rw [hmul]
      _ = (wx0 + wx1) * (wb0 + wb1) * (wc0 + wc1) * (b * S) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hEc : sumFin (fun v => lam v * cornerC c0 c1 v) * k = sumFin lam * (c * S) := by
    have hfac : sumFin (fun v => lam v * cornerC c0 c1 v) =
        (wx0 + wx1) * (wb0 + wb1) * (wc0 * c0 + wc1 * c1) := by
      rw [sumFin8_eq]
      have h8 := factor8 wx0 wx1 wb0 wb1 (wc0 * c0) (wc1 * c1)
      dsimp only [lam, cornerC]
      simp only [Nat.reduceDiv, Nat.reduceMod, beq_iff_eq, ↓reduceIte,
        show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, Nat.mul_assoc] at h8 ⊢
      exact h8
    rw [hfac, hQ]
    have hmul : (wc0 * c0 + wc1 * c1) * k = (wc0 + wc1) * (c * S) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; exact hceq
    calc (wx0 + wx1) * (wb0 + wb1) * (wc0 * c0 + wc1 * c1) * k
        = (wx0 + wx1) * (wb0 + wb1) * ((wc0 * c0 + wc1 * c1) * k) := by
            simp only [Nat.mul_assoc]
      _ = (wx0 + wx1) * (wb0 + wb1) * ((wc0 + wc1) * (c * S)) := by rw [hmul]
      _ = (wx0 + wx1) * (wb0 + wb1) * (wc0 + wc1) * (c * S) := by
            simp only [Nat.mul_assoc]
  have hconv : ∀ (p q : Nat) (pv qv : Fin 8 → Nat),
      sumFin (fun v => lam v * pv v) * k = sumFin lam * (p * S) →
      sumFin (fun v => lam v * qv v) * k = sumFin lam * (q * S) →
      sumFin lam * ((k - (p + q)) * S) ≤ sumFin (fun v => lam v * (S - (pv v + qv v))) * k := by
    intro p q pv qv hp hq
    by_cases hle : p + q ≤ k
    · have hl : sumFin lam * ((k - (p + q)) * S) +
          sumFin lam * (p * S) + sumFin lam * (q * S) = sumFin lam * (k * S) := by
        rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.add_mul, ← Nat.add_mul]
        have : k - (p + q) + p + q = k := by omega
        rw [this]
      have hr : sumFin (fun v => lam v * S) ≤
          sumFin (fun v => lam v * (S - (pv v + qv v))) +
          sumFin (fun v => lam v * pv v) +
          sumFin (fun v => lam v * qv v) := by
        rw [← sumFin_add, ← sumFin_add]
        apply sumFin_le
        intro v
        have : lam v * S ≤ lam v * (S - (pv v + qv v)) + lam v * pv v + lam v * qv v := by
          rw [← Nat.mul_add, ← Nat.mul_add]
          exact Nat.mul_le_mul_left (lam v) (by omega)
        exact this
      have hrk : sumFin (fun v => lam v * S) * k ≤
          sumFin (fun v => lam v * (S - (pv v + qv v))) * k +
          sumFin (fun v => lam v * pv v) * k +
          sumFin (fun v => lam v * qv v) * k := by
        have := Nat.mul_le_mul_right k hr
        simpa only [Nat.add_mul] using this
      have hlamS : sumFin (fun v => lam v * S) * k = sumFin lam * (k * S) := by
        rw [sumFin_mul_right, Nat.mul_assoc, Nat.mul_comm S k]
      omega
    · have hz : k - (p + q) = 0 := by omega
      simp [hz]
  exact ⟨lam, hQpos, hEx, hEb, hEc,
    hconv b c (cornerB b0 b1) (cornerC c0 c1) hEb hEc,
    hconv x c (cornerX x0 x1) (cornerC c0 c1) hEx hEc,
    hconv x b (cornerX x0 x1) (cornerB b0 b1) hEx hEb⟩

end Trilinear

end Erdos644
