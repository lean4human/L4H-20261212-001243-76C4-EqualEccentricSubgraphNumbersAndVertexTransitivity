import Target

open SimpleGraph

/-- The edge list of a four-regular graph on nine vertices. -/
def C76.E : List (ℕ × ℕ) :=
  [(0,3),(0,4),(0,6),(0,8),(1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(2,8),
   (3,5),(3,6),(3,7),(4,7),(4,8),(5,8)]

def C76.adjN (a b : ℕ) : Bool :=
  C76.E.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)

theorem C76.adjN_symm (a b : ℕ) : C76.adjN a b = C76.adjN b a := by
  unfold C76.adjN
  simp only [Bool.or_comm]

theorem C76.adjN_irrefl : ∀ a : Fin 9, C76.adjN a.val a.val = false := by decide

def C76.G : SimpleGraph (Fin 9) where
  Adj a b := C76.adjN a.val b.val = true
  symm := ⟨fun a b h => by rw [C76.adjN_symm]; exact h⟩
  loopless := ⟨fun a h => by rw [C76.adjN_irrefl] at h; exact Bool.false_ne_true h⟩

instance C76.decAdj : DecidableRel C76.G.Adj := fun a b =>
  inferInstanceAs (Decidable (C76.adjN a.val b.val = true))

/-- Edges of `L` whose bit is set in the mask `m`. -/
def C76.sel : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | e :: t, m => if m % 2 = 1 then e :: C76.sel t (m / 2) else C76.sel t (m / 2)

/-- One synchronous breadth-first step along the edges of `S`. -/
def C76.step (S : List (ℕ × ℕ)) (R : ℕ) : ℕ :=
  S.foldr (fun e acc => acc ||| (if R.testBit e.1 then 2 ^ e.2 else 0) |||
    (if R.testBit e.2 then 2 ^ e.1 else 0)) R

def C76.supp (S : List (ℕ × ℕ)) : ℕ :=
  S.foldr (fun e acc => acc ||| 2 ^ e.1 ||| 2 ^ e.2) 0

def C76.iter (S : List (ℕ × ℕ)) : ℕ → ℕ → ℕ
  | 0, R => R
  | k + 1, R =>
    let R' := C76.step S R
    if R' = R then R else C76.iter S k R'

def C76.connS : List (ℕ × ℕ) → Bool
  | [] => false
  | e :: t => C76.iter (e :: t) 8 (2 ^ e.1 ||| 2 ^ e.2) == C76.supp (e :: t)

def C76.connM (L : List (ℕ × ℕ)) (m : ℕ) : Bool := C76.connS (C76.sel L m)

theorem C76.testBit_pow (n x : ℕ) : (2 ^ n).testBit x = true ↔ x = n := by
  rw [Nat.testBit_two_pow, decide_eq_true_iff]
  exact eq_comm

theorem C76.testBit_ite (c : Bool) (n x : ℕ) :
    (if c = true then 2 ^ n else 0).testBit x = true ↔ c = true ∧ x = n := by
  cases c
  · simp
  · simp only [ite_true, true_and]
    exact C76.testBit_pow n x

theorem C76.testBit_step (S : List (ℕ × ℕ)) (R x : ℕ) :
    (C76.step S R).testBit x = true ↔ R.testBit x = true ∨
      ∃ e ∈ S, (R.testBit e.1 = true ∧ x = e.2) ∨ (R.testBit e.2 = true ∧ x = e.1) := by
  induction S with
  | nil => simp [C76.step]
  | cons e t ih =>
    have h : C76.step (e :: t) R = C76.step t R ||| (if R.testBit e.1 then 2 ^ e.2 else 0) |||
        (if R.testBit e.2 then 2 ^ e.1 else 0) := rfl
    rw [h, Nat.testBit_lor, Nat.testBit_lor, Bool.or_eq_true, Bool.or_eq_true, ih,
      C76.testBit_ite, C76.testBit_ite]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    simp only [or_assoc, or_comm, or_left_comm]

theorem C76.testBit_supp (S : List (ℕ × ℕ)) (x : ℕ) :
    (C76.supp S).testBit x = true ↔ ∃ e ∈ S, x = e.1 ∨ x = e.2 := by
  induction S with
  | nil => simp [C76.supp]
  | cons e t ih =>
    have h : C76.supp (e :: t) = C76.supp t ||| 2 ^ e.1 ||| 2 ^ e.2 := rfl
    rw [h, Nat.testBit_lor, Nat.testBit_lor, Bool.or_eq_true, Bool.or_eq_true, ih,
      C76.testBit_pow, C76.testBit_pow]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    simp only [or_assoc, or_comm, or_left_comm]

theorem C76.iter_eq (S : List (ℕ × ℕ)) : ∀ k R, C76.iter S k R = (C76.step S)^[k] R := by
  intro k
  induction k with
  | zero => intro R; rfl
  | succ k ih =>
    intro R
    show (if C76.step S R = R then R else C76.iter S k (C76.step S R)) = _
    split_ifs with h
    · exact (Function.iterate_fixed h (k + 1)).symm
    · rw [ih, Function.iterate_succ_apply]

theorem C76.step_mono (S : List (ℕ × ℕ)) (R x : ℕ) (h : R.testBit x = true) :
    (C76.step S R).testBit x = true := (C76.testBit_step S R x).2 (Or.inl h)

theorem C76.iterate_mono (S : List (ℕ × ℕ)) (R x : ℕ) :
    ∀ j k, j ≤ k → ((C76.step S)^[j] R).testBit x = true →
      ((C76.step S)^[k] R).testBit x = true := by
  intro j k hjk h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact C76.step_mono S _ x ih

/-- The subgraph whose edges are the selected list `S`. -/
def C76.sgS (S : List (ℕ × ℕ)) (hS : ∀ e ∈ S, C76.adjN e.1 e.2 = true) :
    C76.G.Subgraph where
  verts := {x | ∃ e ∈ S, x.val = e.1 ∨ x.val = e.2}
  Adj x y := ∃ e ∈ S, (x.val = e.1 ∧ y.val = e.2) ∨ (x.val = e.2 ∧ y.val = e.1)
  adj_sub := by
    rintro x y ⟨e, he, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · show C76.adjN x.val y.val = true
      rw [h1, h2]; exact hS e he
    · show C76.adjN x.val y.val = true
      rw [h1, h2, C76.adjN_symm]; exact hS e he
  edge_vert := by
    rintro x y ⟨e, he, (⟨h1, _⟩ | ⟨h1, _⟩)⟩
    · exact ⟨e, he, Or.inl h1⟩
    · exact ⟨e, he, Or.inr h1⟩
  symm := ⟨fun x y h => by
    obtain ⟨e, he, h⟩ := h
    exact ⟨e, he, by tauto⟩⟩

theorem C76.connS_iff (S : List (ℕ × ℕ)) (hS : ∀ e ∈ S, C76.adjN e.1 e.2 = true)
    (hlt : ∀ e ∈ S, e.1 < 9 ∧ e.2 < 9) (hne : S ≠ []) :
    C76.connS S = true ↔ (C76.sgS S hS).Connected := by
  obtain ⟨e0, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  set S := e0 :: t with hSdef
  set H := C76.sgS S hS with hH
  have he0 : e0 ∈ S := List.mem_cons_self
  have h01 := hlt e0 he0
  let s0 : Fin 9 := ⟨e0.1, h01.1⟩
  have hs0 : s0 ∈ H.verts := ⟨e0, he0, Or.inl rfl⟩
  let R0 : ℕ := 2 ^ e0.1 ||| 2 ^ e0.2
  have hR0 : ∀ x, R0.testBit x = true ↔ x = e0.1 ∨ x = e0.2 := by
    intro x
    show (2 ^ e0.1 ||| 2 ^ e0.2).testBit x = true ↔ _
    rw [Nat.testBit_lor, Bool.or_eq_true, C76.testBit_pow, C76.testBit_pow]
  -- every bit reached by the search is a vertex reachable from `s0`
  have reach : ∀ k x, ((C76.step S)^[k] R0).testBit x = true →
      ∃ hx : x < 9, ∃ hv : (⟨x, hx⟩ : Fin 9) ∈ H.verts,
        H.coe.Reachable ⟨s0, hs0⟩ ⟨⟨x, hx⟩, hv⟩ := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [Function.iterate_zero_apply, hR0] at hx
      rcases hx with rfl | rfl
      · exact ⟨h01.1, hs0, Reachable.refl _⟩
      · refine ⟨h01.2, ⟨e0, he0, Or.inr rfl⟩, ?_⟩
        apply Adj.reachable
        exact ⟨e0, he0, Or.inl ⟨rfl, rfl⟩⟩
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', C76.testBit_step] at hx
      rcases hx with hx | ⟨e, he, (⟨ha, rfl⟩ | ⟨ha, rfl⟩)⟩
      · exact ih x hx
      · obtain ⟨hlt1, hv1, hr1⟩ := ih e.1 ha
        refine ⟨(hlt e he).2, ⟨e, he, Or.inr rfl⟩, hr1.trans (Adj.reachable ?_)⟩
        exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨hlt1, hv1, hr1⟩ := ih e.2 ha
        refine ⟨(hlt e he).1, ⟨e, he, Or.inl rfl⟩, hr1.trans (Adj.reachable ?_)⟩
        exact ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
  have hconnS : C76.connS S = (C76.iter S 8 R0 == C76.supp S) := rfl
  constructor
  · intro hc
    rw [hconnS, beq_iff_eq, C76.iter_eq] at hc
    rw [Subgraph.connected_iff', connected_iff_exists_forall_reachable]
    refine ⟨⟨s0, hs0⟩, ?_⟩
    rintro ⟨y, hy⟩
    have hyb : (C76.supp S).testBit y.val = true := by
      obtain ⟨e, he, hye⟩ := hy
      exact (C76.testBit_supp S y.val).2 ⟨e, he, hye⟩
    rw [← hc] at hyb
    obtain ⟨_, _, hr⟩ := reach 8 y.val hyb
    exact hr
  · intro hc
    rw [hconnS, beq_iff_eq, C76.iter_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.2
    constructor
    · intro hi
      obtain ⟨_, ⟨e, he, hie⟩, _⟩ := reach 8 i hi
      exact (C76.testBit_supp S i).2 ⟨e, he, hie⟩
    · intro hi
      obtain ⟨e, he, hie⟩ := (C76.testBit_supp S i).1 hi
      have hi9 : i < 9 := by rcases hie with rfl | rfl <;> simp [hlt e he]
      have hv : (⟨i, hi9⟩ : Fin 9) ∈ H.verts := ⟨e, he, hie⟩
      have hcc : H.coe.Connected := (Subgraph.connected_iff' (H := H)).1 hc
      obtain ⟨p, hp⟩ := hcc.exists_isPath ⟨s0, hs0⟩ ⟨⟨i, hi9⟩, hv⟩
      classical
      have hlen : p.length < Fintype.card H.verts := hp.length_lt
      have hcard : Fintype.card H.verts ≤ 9 := by
        simpa using Fintype.card_le_of_injective (Subtype.val : H.verts → Fin 9)
          Subtype.val_injective
      -- the search reaches the vertices of a walk in order
      have walk : ∀ (a b : H.verts) (q : H.coe.Walk a b) (j : ℕ),
          ((C76.step S)^[j] R0).testBit a.val.val = true →
          ((C76.step S)^[j + q.length] R0).testBit b.val.val = true := by
        intro a b q
        induction q with
        | nil => intro j hj; simpa using hj
        | @cons a c b hac q ih =>
          intro j hj
          have hstep : ((C76.step S)^[j + 1] R0).testBit c.val.val = true := by
            rw [Function.iterate_succ_apply', C76.testBit_step]
            obtain ⟨e, he, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ := hac
            · exact Or.inr ⟨e, he, Or.inl ⟨h1 ▸ hj, h2⟩⟩
            · exact Or.inr ⟨e, he, Or.inr ⟨h1 ▸ hj, h2⟩⟩
          have := ih (j + 1) hstep
          rw [Walk.length_cons]
          rwa [show j + (q.length + 1) = j + 1 + q.length by omega]
      have h0 : ((C76.step S)^[0] R0).testBit s0.val = true := by
        rw [Function.iterate_zero_apply, hR0]; exact Or.inl rfl
      have hw := walk _ _ p 0 h0
      exact C76.iterate_mono S R0 i _ 8 (by omega) hw

theorem C76.sel_sub : ∀ (L : List (ℕ × ℕ)) (m : ℕ), ∀ e ∈ C76.sel L m, e ∈ L
  | [], _, e, he => by simp [C76.sel] at he
  | a :: t, m, e, he => by
    unfold C76.sel at he
    split_ifs at he
    · rcases List.mem_cons.1 he with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (C76.sel_sub t _ e h)
    · exact List.mem_cons_of_mem _ (C76.sel_sub t _ e he)

theorem C76.connS_nil : C76.connS [] = false := rfl

/-- Bits of the mask chosen by a predicate on the edges of `L`. -/
def C76.enc (P : ℕ × ℕ → Prop) [DecidablePred P] : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e :: t => (if P e then 1 else 0) + 2 * C76.enc P t

theorem C76.sel_enc (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ∀ L : List (ℕ × ℕ), C76.sel L (C76.enc P L) = L.filter (fun e => decide (P e))
  | [] => rfl
  | e :: t => by
    have ih := C76.sel_enc P t
    by_cases h : P e
    · have h1 : (1 + 2 * C76.enc P t) % 2 = 1 := by omega
      have h2 : (1 + 2 * C76.enc P t) / 2 = C76.enc P t := by omega
      simp only [C76.enc, h, ite_true, C76.sel, h1, h2, ih, List.filter_cons, decide_true]
    · have h1 : (0 + 2 * C76.enc P t) % 2 = 0 := by omega
      have h2 : (0 + 2 * C76.enc P t) / 2 = C76.enc P t := by omega
      simp only [C76.enc, h, ite_false, C76.sel, h1, h2, ih, List.filter_cons, decide_false]
      simp

theorem C76.enc_lt (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ∀ L : List (ℕ × ℕ), C76.enc P L < 2 ^ L.length
  | [] => by simp [C76.enc]
  | e :: t => by
    have := C76.enc_lt P t
    simp only [C76.enc, List.length_cons, pow_succ]
    split_ifs <;> omega

theorem C76.enc_congr (P Q : ℕ × ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    ∀ L : List (ℕ × ℕ), (∀ e ∈ L, (P e ↔ Q e)) → C76.enc P L = C76.enc Q L
  | [] => fun _ => rfl
  | e :: t => fun h => by
    simp only [C76.enc]
    rw [C76.enc_congr P Q t (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    by_cases hp : P e
    · rw [if_pos hp, if_pos ((h e List.mem_cons_self).1 hp)]
    · rw [if_neg hp, if_neg (fun hq => hp ((h e List.mem_cons_self).2 hq))]

theorem C76.enc_sel : ∀ (L : List (ℕ × ℕ)), L.Nodup → ∀ m, m < 2 ^ L.length →
    C76.enc (fun e => e ∈ C76.sel L m) L = m
  | [], _, m, hm => by simp at hm; simp [C76.enc, hm]
  | e :: t, hnd, m, hm => by
    have hnd' := List.nodup_cons.1 hnd
    have hm2 : m / 2 < 2 ^ t.length := by
      rw [List.length_cons, pow_succ] at hm; omega
    have ih := C76.enc_sel t hnd'.2 (m / 2) hm2
    simp only [C76.enc]
    by_cases hb : m % 2 = 1
    · have hsel : C76.sel (e :: t) m = e :: C76.sel t (m / 2) := by simp [C76.sel, hb]
      rw [hsel, if_pos List.mem_cons_self]
      rw [C76.enc_congr _ (fun x => x ∈ C76.sel t (m / 2)) t, ih]
      · omega
      · intro x hx
        constructor
        · intro h
          rcases List.mem_cons.1 h with rfl | h
          · exact absurd hx hnd'.1
          · exact h
        · exact fun h => List.mem_cons_of_mem _ h
    · have hsel : C76.sel (e :: t) m = C76.sel t (m / 2) := by simp [C76.sel, hb]
      rw [hsel, if_neg (fun h => hnd'.1 (C76.sel_sub t _ e h))]
      rw [ih]
      omega

/-- Allowed subgraphs: connected, with every vertex accepted by `ok`. -/
def C76.Sub (ok : ℕ → Bool) : Type :=
  {H : C76.G.Subgraph // H.Connected ∧ ∀ x ∈ H.verts, ok x.val = true}

theorem C76.count (L : List (ℕ × ℕ)) (ok : ℕ → Bool)
    (h1 : ∀ e ∈ L, C76.adjN e.1 e.2 = true ∧ e.1 < 9 ∧ e.2 < 9 ∧ ok e.1 = true ∧ ok e.2 = true)
    (h2 : ∀ a b : Fin 9, C76.adjN a.val b.val = true → ok a.val = true → ok b.val = true →
      (a.val, b.val) ∈ L ∨ (b.val, a.val) ∈ L)
    (h3 : (L.map fun e => s(e.1, e.2)).Nodup) :
    Nat.card (C76.Sub ok) = Nat.card {x : Fin 9 // ok x.val = true} +
      Nat.card {m : Fin (2 ^ L.length) // C76.connM L m.val = true} := by
  classical
  have hnd : L.Nodup := List.Nodup.of_map _ h3
  have hS : ∀ m, ∀ e ∈ C76.sel L m, C76.adjN e.1 e.2 = true :=
    fun m e he => (h1 e (C76.sel_sub L m e he)).1
  have hlt : ∀ m, ∀ e ∈ C76.sel L m, e.1 < 9 ∧ e.2 < 9 :=
    fun m e he => ⟨(h1 e (C76.sel_sub L m e he)).2.1, (h1 e (C76.sel_sub L m e he)).2.2.1⟩
  have hne : ∀ m, C76.connM L m = true → C76.sel L m ≠ [] := by
    intro m hm h
    rw [C76.connM, h, C76.connS_nil] at hm
    exact Bool.false_ne_true hm
  -- membership of an edge of `L` is read off the adjacency of the subgraph
  have memAdj : ∀ m, ∀ e ∈ L, ∀ (x y : Fin 9), x.val = e.1 → y.val = e.2 →
      ((C76.sgS (C76.sel L m) (hS m)).Adj x y ↔ e ∈ C76.sel L m) := by
    intro m e he x y hx hy
    constructor
    · rintro ⟨e', he', (⟨h1', h2'⟩ | ⟨h1', h2'⟩)⟩
      · have : e = e' := Prod.ext (hx ▸ h1') (hy ▸ h2')
        exact this ▸ he'
      · have hs : s(e.1, e.2) = s(e'.1, e'.2) := by
          rw [← hx, ← hy, h1', h2']; exact Sym2.eq_swap
        have := List.inj_on_of_nodup_map h3 he (C76.sel_sub L m e' he') hs
        exact this ▸ he'
    · intro h
      exact ⟨e, h, Or.inl ⟨hx, hy⟩⟩
  let φ : {x : Fin 9 // ok x.val = true} ⊕ {m : Fin (2 ^ L.length) // C76.connM L m.val = true} →
      C76.Sub ok := fun z => match z with
    | Sum.inl x => ⟨C76.G.singletonSubgraph x.1, Subgraph.singletonSubgraph_connected, by
        intro y hy
        rw [SimpleGraph.singletonSubgraph_verts, Set.mem_singleton_iff] at hy
        exact hy ▸ x.2⟩
    | Sum.inr m => ⟨C76.sgS (C76.sel L m.1) (hS m.1),
        (C76.connS_iff _ (hS m.1) (hlt m.1) (hne m.1 m.2)).1 m.2, by
        rintro y ⟨e, he, hy⟩
        have := h1 e (C76.sel_sub L _ e he)
        rcases hy with hy | hy <;> rw [hy]
        · exact this.2.2.2.1
        · exact this.2.2.2.2⟩
  have hinj : Function.Injective φ := by
    rintro (x | m) (y | m')
    · intro h
      have hv := congrArg (fun H : C76.Sub ok => H.1.verts) h
      simp only [φ, SimpleGraph.singletonSubgraph_verts, Set.singleton_eq_singleton_iff] at hv
      exact congrArg Sum.inl (Subtype.ext hv)
    · intro h
      exfalso
      obtain ⟨e, t, ht⟩ := List.exists_cons_of_ne_nil (hne m'.1 m'.2)
      have he : e ∈ C76.sel L m'.1 := ht ▸ List.mem_cons_self
      have hadj : (C76.sgS (C76.sel L m'.1) (hS m'.1)).Adj ⟨e.1, (hlt _ e he).1⟩
          ⟨e.2, (hlt _ e he).2⟩ := ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
      have hA := congrArg (fun H : C76.Sub ok => H.1.Adj) h
      simp only [φ] at hA
      rw [← hA] at hadj
      exact hadj
    · intro h
      exfalso
      obtain ⟨e, t, ht⟩ := List.exists_cons_of_ne_nil (hne m.1 m.2)
      have he : e ∈ C76.sel L m.1 := ht ▸ List.mem_cons_self
      have hadj : (C76.sgS (C76.sel L m.1) (hS m.1)).Adj ⟨e.1, (hlt _ e he).1⟩
          ⟨e.2, (hlt _ e he).2⟩ := ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
      have hA := congrArg (fun H : C76.Sub ok => H.1.Adj) h
      simp only [φ] at hA
      rw [hA] at hadj
      exact hadj
    · intro h
      have hA := congrArg (fun H : C76.Sub ok => H.1.Adj) h
      simp only [φ] at hA
      have hmem : ∀ e ∈ L, (e ∈ C76.sel L m.1 ↔ e ∈ C76.sel L m'.1) := by
        intro e he
        have h9 := h1 e he
        rw [← memAdj m.1 e he ⟨e.1, h9.2.1⟩ ⟨e.2, h9.2.2.1⟩ rfl rfl,
          ← memAdj m'.1 e he ⟨e.1, h9.2.1⟩ ⟨e.2, h9.2.2.1⟩ rfl rfl, hA]
      have := C76.enc_congr _ _ L hmem
      rw [C76.enc_sel L hnd _ m.1.2, C76.enc_sel L hnd _ m'.1.2] at this
      exact congrArg Sum.inr (Subtype.ext (Fin.ext this))
  have hsurj : Function.Surjective φ := by
    rintro ⟨H, hc, hok⟩
    by_cases hE : ∃ x y, H.Adj x y
    · obtain ⟨x0, y0, hxy0⟩ := hE
      let P : ℕ × ℕ → Prop := fun e => ∃ x y : Fin 9, x.val = e.1 ∧ y.val = e.2 ∧ H.Adj x y
      let m := C76.enc P L
      have hm : m < 2 ^ L.length := C76.enc_lt P L
      have hsel : C76.sel L m = L.filter (fun e => decide (P e)) := C76.sel_enc P L
      -- adjacency of `H` is exactly the selected edges
      have hadj : ∀ a b : Fin 9, H.Adj a b ↔
          ∃ e ∈ C76.sel L m, (a.val = e.1 ∧ b.val = e.2) ∨ (a.val = e.2 ∧ b.val = e.1) := by
        intro a b
        rw [hsel]
        constructor
        · intro hab
          have hG : C76.adjN a.val b.val = true := H.adj_sub hab
          rcases h2 a b hG (hok a (H.edge_vert hab)) (hok b (H.edge_vert hab.symm)) with h | h
          · exact ⟨_, List.mem_filter.2 ⟨h, decide_eq_true ⟨a, b, rfl, rfl, hab⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨_, List.mem_filter.2 ⟨h, decide_eq_true ⟨b, a, rfl, rfl, hab.symm⟩⟩,
              Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨e, he, hab⟩
          obtain ⟨_, hP⟩ := List.mem_filter.1 he
          obtain ⟨x, y, hx, hy, hxy⟩ := of_decide_eq_true hP
          rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have : a = x := Fin.ext (ha.trans hx.symm)
            have : b = y := Fin.ext (hb.trans hy.symm)
            subst a b; exact hxy
          · have : a = y := Fin.ext (ha.trans hy.symm)
            have : b = x := Fin.ext (hb.trans hx.symm)
            subst a b; exact hxy.symm
      have hverts : ∀ a : Fin 9, a ∈ H.verts ↔ ∃ e ∈ C76.sel L m, a.val = e.1 ∨ a.val = e.2 := by
        intro a
        constructor
        · intro ha
          have hnt : Nontrivial H.verts := by
            refine ⟨⟨⟨x0, H.edge_vert hxy0⟩, ⟨y0, H.edge_vert hxy0.symm⟩, ?_⟩⟩
            intro h
            exact H.loopless.irrefl x0 (by
              have : x0 = y0 := congrArg Subtype.val h
              rw [← this] at hxy0; exact hxy0)
          obtain ⟨w, hw⟩ := hc.preconnected.exists_adj_of_nontrivial ⟨a, ha⟩
          obtain ⟨e, he, hae⟩ := (hadj a w).1 hw
          exact ⟨e, he, by rcases hae with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]⟩
        · rintro ⟨e, he, hae⟩
          have h9 := hlt m e he
          rcases hae with hae | hae
          · have : H.Adj a ⟨e.2, h9.2⟩ := (hadj _ _).2 ⟨e, he, Or.inl ⟨hae, rfl⟩⟩
            exact H.edge_vert this
          · have : H.Adj a ⟨e.1, h9.1⟩ := (hadj _ _).2 ⟨e, he, Or.inr ⟨hae, rfl⟩⟩
            exact H.edge_vert this
      have hsg : C76.sgS (C76.sel L m) (hS m) = H := by
        apply Subgraph.ext
        · ext a; exact (hverts a).symm
        · funext a b; exact propext (hadj a b).symm
      have hcm : C76.connM L m = true := by
        have hne' : C76.sel L m ≠ [] := by
          intro h0
          obtain ⟨e, he, _⟩ := (hadj x0 y0).1 hxy0
          rw [h0] at he; exact List.not_mem_nil he
        rw [C76.connM, C76.connS_iff _ (hS m) (hlt m) hne', hsg]
        exact hc
      refine ⟨Sum.inr ⟨⟨m, hm⟩, hcm⟩, ?_⟩
      exact Subtype.ext hsg
    · push_neg at hE
      obtain ⟨x, hx⟩ := hc.nonempty
      refine ⟨Sum.inl ⟨x, hok x hx⟩, ?_⟩
      apply Subtype.ext
      apply Subgraph.ext
      · ext y
        simp only [φ, SimpleGraph.singletonSubgraph_verts, Set.mem_singleton_iff]
        constructor
        · rintro rfl; exact hx
        · intro hy
          by_contra hyx
          have hnt : Nontrivial H.verts := ⟨⟨⟨y, hy⟩, ⟨x, hx⟩, fun h => hyx (congrArg Subtype.val h)⟩⟩
          obtain ⟨w, hw⟩ := hc.preconnected.exists_adj_of_nontrivial ⟨y, hy⟩
          exact hE y w hw
      · funext a b
        simp only [φ, SimpleGraph.singletonSubgraph_adj, Pi.bot_apply]
        exact propext ⟨False.elim, fun h => hE a b h⟩
  rw [← Nat.card_sum]
  exact (Nat.card_eq_of_bijective φ ⟨hinj, hsurj⟩).symm

theorem C76.split' (p : ℕ → Bool) (lo a b c1 c2 : ℕ)
    (h1 : ((List.range' lo a).filter p).length = c1)
    (h2 : ((List.range' (lo + a) b).filter p).length = c2) :
    ((List.range' lo (a + b)).filter p).length = c1 + c2 := by
  rw [← List.range'_append, List.filter_append, List.length_append, Nat.one_mul, h1, h2]

theorem C76.card_fin (N : ℕ) (p : ℕ → Bool) :
    Nat.card {m : Fin N // p m.val = true} = ((List.range N).filter p).length := by
  have hnd : ((List.range N).filter p).Nodup := List.nodup_range.filter p
  rw [← List.toFinset_card_of_nodup hnd, ← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  exact {
    toFun := fun m => ⟨m.1.val, by simp [m.1.isLt, m.2]⟩
    invFun := fun x => ⟨⟨x.1, by have := x.2; simp at this; exact this.1⟩,
      by have := x.2; simp at this; exact this.2⟩
    left_inv := fun m => rfl
    right_inv := fun x => rfl }

noncomputable def C76.pc (v u : Fin 9) : ℕ :=
  Nat.card {H : C76.G.Subgraph // H.Connected ∧ v ∈ H.verts ∧ u ∈ H.verts}

noncomputable def C76.A (v : Fin 9) : ℕ := Nat.card {H : C76.G.Subgraph // H.Connected ∧ v ∉ H.verts}

noncomputable def C76.B (v u : Fin 9) : ℕ :=
  Nat.card {H : C76.G.Subgraph // H.Connected ∧ v ∉ H.verts ∧ u ∉ H.verts}

noncomputable def C76.T : ℕ := Nat.card {H : C76.G.Subgraph // H.Connected}

theorem C76.split3 (P Q : C76.G.Subgraph → Prop) [DecidablePred P] [DecidablePred Q] :
    (Finset.univ.filter P).card = (Finset.univ.filter (fun x => P x ∧ Q x)).card +
      (Finset.univ.filter (fun x => P x ∧ ¬ Q x)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter P) Q,
    Finset.filter_filter, Finset.filter_filter]

/-- Inclusion and exclusion over the two named vertices. -/
theorem C76.ie (v u : Fin 9) : C76.pc v u + C76.A v + C76.A u = C76.T + C76.B v u := by
  classical
  simp only [C76.pc, C76.A, C76.B, C76.T, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have i1 := C76.split3 (fun H => H.Connected) (fun H => v ∈ H.verts)
  have i2 := C76.split3 (fun H => H.Connected ∧ v ∈ H.verts) (fun H => u ∈ H.verts)
  have i3 := C76.split3 (fun H => H.Connected ∧ u ∉ H.verts) (fun H => v ∈ H.verts)
  have i4 := C76.split3 (fun H => H.Connected) (fun H => u ∈ H.verts)
  have r1 : (Finset.univ.filter fun H : C76.G.Subgraph =>
      (H.Connected ∧ v ∈ H.verts) ∧ u ∈ H.verts) =
      Finset.univ.filter (fun H : C76.G.Subgraph => H.Connected ∧ v ∈ H.verts ∧ u ∈ H.verts) :=
    Finset.filter_congr (fun H _ => and_assoc)
  have r2 : (Finset.univ.filter fun H : C76.G.Subgraph =>
      (H.Connected ∧ u ∉ H.verts) ∧ ¬ v ∈ H.verts) =
      Finset.univ.filter (fun H : C76.G.Subgraph => H.Connected ∧ v ∉ H.verts ∧ u ∉ H.verts) :=
    Finset.filter_congr (fun H _ =>
      ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩)
  have r3 : (Finset.univ.filter fun H : C76.G.Subgraph =>
      (H.Connected ∧ u ∉ H.verts) ∧ v ∈ H.verts) =
      (Finset.univ.filter fun H : C76.G.Subgraph => (H.Connected ∧ v ∈ H.verts) ∧ ¬ u ∈ H.verts) :=
    Finset.filter_congr (fun H _ =>
      ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩)
  rw [r1] at i2
  rw [r2, r3] at i3
  omega

theorem C76.conn_map {H : C76.G.Subgraph} (f : C76.G →g C76.G) (hH : H.Connected) :
    (H.map f).Connected := by
  rw [Subgraph.connected_iff_forall_exists_walk_subgraph] at hH ⊢
  obtain ⟨⟨x, hx⟩, hw⟩ := hH
  refine ⟨⟨f x, Subgraph.map_verts f H ▸ Set.mem_image_of_mem f hx⟩, ?_⟩
  intro a b ha hb
  rw [Subgraph.map_verts] at ha hb
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨p, hp⟩ := hw ha' hb'
  refine ⟨p.map f, ?_⟩
  rw [Walk.toSubgraph_map]
  exact Subgraph.map_mono hp

/-- Transport of subgraphs along an automorphism. -/
def C76.mapEquiv (σ : C76.G ≃g C76.G) : C76.G.Subgraph ≃ C76.G.Subgraph where
  toFun H := H.map σ.toHom
  invFun H := H.map σ.symm.toHom
  left_inv H := by
    show (H.map σ.toHom).map σ.symm.toHom = H
    rw [← Subgraph.map_comp]
    have : σ.symm.toHom.comp σ.toHom = Hom.id := by ext x; simp
    rw [this, Subgraph.map_id]
  right_inv H := by
    show (H.map σ.symm.toHom).map σ.toHom = H
    rw [← Subgraph.map_comp]
    have : σ.toHom.comp σ.symm.toHom = Hom.id := by ext x; simp
    rw [this, Subgraph.map_id]

theorem C76.mapEquiv_conn (σ : C76.G ≃g C76.G) (H : C76.G.Subgraph) :
    (C76.mapEquiv σ H).Connected ↔ H.Connected := by
  constructor
  · intro h
    have := C76.conn_map σ.symm.toHom h
    rwa [show (C76.mapEquiv σ H).map σ.symm.toHom = H from (C76.mapEquiv σ).left_inv H] at this
  · exact C76.conn_map σ.toHom

theorem C76.mapEquiv_mem (σ : C76.G ≃g C76.G) (H : C76.G.Subgraph) (v : Fin 9) :
    σ v ∈ (C76.mapEquiv σ H).verts ↔ v ∈ H.verts := by
  show σ v ∈ (H.map σ.toHom).verts ↔ _
  rw [Subgraph.map_verts]
  exact σ.injective.mem_set_image

theorem C76.A_aut (σ : C76.G ≃g C76.G) (v : Fin 9) : C76.A (σ v) = C76.A v := by
  unfold C76.A
  symm
  apply Nat.card_congr
  refine (C76.mapEquiv σ).subtypeEquiv ?_
  intro H
  rw [C76.mapEquiv_conn, C76.mapEquiv_mem]

theorem C76.B_aut (σ : C76.G ≃g C76.G) (v u : Fin 9) : C76.B (σ v) (σ u) = C76.B v u := by
  unfold C76.B
  symm
  apply Nat.card_congr
  refine (C76.mapEquiv σ).subtypeEquiv ?_
  intro H
  rw [C76.mapEquiv_conn, C76.mapEquiv_mem, C76.mapEquiv_mem]

theorem C76.B_symm (v u : Fin 9) : C76.B v u = C76.B u v := by
  unfold C76.B
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun H => by tauto)

theorem C76.B_self (v : Fin 9) : C76.B v v = C76.A v := by
  unfold C76.B C76.A
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun H => by tauto)

theorem C76.A_sub (v : Fin 9) : C76.A v = Nat.card (C76.Sub (fun x => x != v.val)) := by
  unfold C76.A C76.Sub
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun H => and_congr_right (fun _ => ?_))
  simp only [bne_iff_ne, ne_eq, Fin.val_inj]
  exact ⟨fun h x hx hxv => h (hxv ▸ hx), fun h hv => h v hv rfl⟩

theorem C76.B_sub (v u : Fin 9) :
    C76.B v u = Nat.card (C76.Sub (fun x => x != v.val && x != u.val)) := by
  unfold C76.B C76.Sub
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun H => and_congr_right (fun _ => ?_))
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Fin.val_inj]
  constructor
  · rintro ⟨hv, hu⟩ x hx
    exact ⟨fun h => hv (h ▸ hx), fun h => hu (h ▸ hx)⟩
  · intro h
    exact ⟨fun hv => (h v hv).1 rfl, fun hu => (h u hu).2 rfl⟩
/-- The twelve automorphisms of the graph, as tables. -/
def C76.tabs : Fin 12 → Fin 9 → Fin 9 :=
  ![![0,2,1,3,8,7,6,5,4],
    ![0,1,2,3,4,5,6,7,8],
    ![0,5,7,6,8,1,3,2,4],
    ![0,7,5,6,4,2,3,1,8],
    ![4,3,2,1,0,5,7,6,8],
    ![8,3,1,2,0,7,5,6,4],
    ![4,6,5,7,0,2,1,3,8],
    ![8,6,7,5,0,1,2,3,4],
    ![4,2,3,1,8,6,7,5,0],
    ![8,1,3,2,4,6,5,7,0],
    ![4,5,6,7,8,3,1,2,0],
    ![8,7,6,5,4,3,2,1,0]]

def C76.itabs : Fin 12 → Fin 9 → Fin 9 :=
  ![![0,2,1,3,8,7,6,5,4],
    ![0,1,2,3,4,5,6,7,8],
    ![0,5,7,6,8,1,3,2,4],
    ![0,7,5,6,4,2,3,1,8],
    ![4,3,2,1,0,5,7,6,8],
    ![4,2,3,1,8,6,7,5,0],
    ![4,6,5,7,0,2,1,3,8],
    ![4,5,6,7,8,3,1,2,0],
    ![8,3,1,2,0,7,5,6,4],
    ![8,1,3,2,4,6,5,7,0],
    ![8,6,7,5,0,1,2,3,4],
    ![8,7,6,5,4,3,2,1,0]]

def C76.bTab : Fin 9 → Fin 9 → ℕ :=
  ![![12184,684,684,1507,1524,684,1507,684,1524],
    ![684,12147,707,707,1507,1449,1449,1477,684],
    ![684,707,12147,707,684,1477,1449,1449,1507],
    ![1507,707,707,12147,684,1449,1477,1449,684],
    ![1524,1507,684,684,12184,684,684,1507,1524],
    ![684,1449,1477,1449,684,12147,707,707,1507],
    ![1507,1449,1449,1477,684,707,12147,707,684],
    ![684,1477,1449,1449,1507,707,707,12147,684],
    ![1524,684,1507,684,1524,1507,684,684,12184]]

def C76.LA0 : List (ℕ × ℕ) := [(1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(2,8),(3,5),(3,6),(3,7),(4,7),(4,8),(5,8)]
def C76.LA1 : List (ℕ × ℕ) := [(0,3),(0,4),(0,6),(0,8),(2,5),(2,6),(2,7),(2,8),(3,5),(3,6),(3,7),(4,7),(4,8),(5,8)]
def C76.LB01 : List (ℕ × ℕ) := [(2,5),(2,6),(2,7),(2,8),(3,5),(3,6),(3,7),(4,7),(4,8),(5,8)]
def C76.LB03 : List (ℕ × ℕ) := [(1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(2,8),(4,7),(4,8),(5,8)]
def C76.LB04 : List (ℕ × ℕ) := [(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(2,8),(3,5),(3,6),(3,7),(5,8)]
def C76.LB12 : List (ℕ × ℕ) := [(0,3),(0,4),(0,6),(0,8),(3,5),(3,6),(3,7),(4,7),(4,8),(5,8)]
def C76.LB15 : List (ℕ × ℕ) := [(0,3),(0,4),(0,6),(0,8),(2,6),(2,7),(2,8),(3,6),(3,7),(4,7),(4,8)]
def C76.LB17 : List (ℕ × ℕ) := [(0,3),(0,4),(0,6),(0,8),(2,5),(2,6),(2,8),(3,5),(3,6),(4,8),(5,8)]

theorem C76.cA0_0 : ((List.range' 0 2048).filter (C76.connM C76.LA0)).length = 1393 := by
  decide +kernel

theorem C76.cA0_1 : ((List.range' 2048 2048).filter (C76.connM C76.LA0)).length = 1453 := by
  decide +kernel

theorem C76.cA0_2 : ((List.range' 4096 2048).filter (C76.connM C76.LA0)).length = 1146 := by
  decide +kernel

theorem C76.cA0_3 : ((List.range' 6144 2048).filter (C76.connM C76.LA0)).length = 1675 := by
  decide +kernel

theorem C76.cA0_4 : ((List.range' 8192 2048).filter (C76.connM C76.LA0)).length = 1453 := by
  decide +kernel

theorem C76.cA0_5 : ((List.range' 10240 2048).filter (C76.connM C76.LA0)).length = 1482 := by
  decide +kernel

theorem C76.cA0_6 : ((List.range' 12288 2048).filter (C76.connM C76.LA0)).length = 1675 := by
  decide +kernel

theorem C76.cA0_7 : ((List.range' 14336 2048).filter (C76.connM C76.LA0)).length = 1899 := by
  decide +kernel

theorem C76.cntA0 : ((List.range' 0 16384).filter (C76.connM C76.LA0)).length = 12176 :=
  C76.split' _ 0 2048 14336 1393 10783 C76.cA0_0
    (C76.split' _ 2048 2048 12288 1453 9330 C76.cA0_1
    (C76.split' _ 4096 2048 10240 1146 8184 C76.cA0_2
    (C76.split' _ 6144 2048 8192 1675 6509 C76.cA0_3
    (C76.split' _ 8192 2048 6144 1453 5056 C76.cA0_4
    (C76.split' _ 10240 2048 4096 1482 3574 C76.cA0_5
    (C76.split' _ 12288 2048 2048 1675 1899 C76.cA0_6
    (C76.cA0_7)))))))

theorem C76.cA1_0 : ((List.range' 0 2048).filter (C76.connM C76.LA1)).length = 1339 := by
  decide +kernel

theorem C76.cA1_1 : ((List.range' 2048 2048).filter (C76.connM C76.LA1)).length = 1377 := by
  decide +kernel

theorem C76.cA1_2 : ((List.range' 4096 2048).filter (C76.connM C76.LA1)).length = 1261 := by
  decide +kernel

theorem C76.cA1_3 : ((List.range' 6144 2048).filter (C76.connM C76.LA1)).length = 1683 := by
  decide +kernel

theorem C76.cA1_4 : ((List.range' 8192 2048).filter (C76.connM C76.LA1)).length = 1473 := by
  decide +kernel

theorem C76.cA1_5 : ((List.range' 10240 2048).filter (C76.connM C76.LA1)).length = 1430 := by
  decide +kernel

theorem C76.cA1_6 : ((List.range' 12288 2048).filter (C76.connM C76.LA1)).length = 1683 := by
  decide +kernel

theorem C76.cA1_7 : ((List.range' 14336 2048).filter (C76.connM C76.LA1)).length = 1893 := by
  decide +kernel

theorem C76.cntA1 : ((List.range' 0 16384).filter (C76.connM C76.LA1)).length = 12139 :=
  C76.split' _ 0 2048 14336 1339 10800 C76.cA1_0
    (C76.split' _ 2048 2048 12288 1377 9423 C76.cA1_1
    (C76.split' _ 4096 2048 10240 1261 8162 C76.cA1_2
    (C76.split' _ 6144 2048 8192 1683 6479 C76.cA1_3
    (C76.split' _ 8192 2048 6144 1473 5006 C76.cA1_4
    (C76.split' _ 10240 2048 4096 1430 3576 C76.cA1_5
    (C76.split' _ 12288 2048 2048 1683 1893 C76.cA1_6
    (C76.cA1_7)))))))

theorem C76.cB01_0 : ((List.range' 0 1024).filter (C76.connM C76.LB01)).length = 677 := by
  decide +kernel

theorem C76.cntB01 : ((List.range' 0 1024).filter (C76.connM C76.LB01)).length = 677 :=
  C76.cB01_0

theorem C76.cB03_0 : ((List.range' 0 2048).filter (C76.connM C76.LB03)).length = 1500 := by
  decide +kernel

theorem C76.cntB03 : ((List.range' 0 2048).filter (C76.connM C76.LB03)).length = 1500 :=
  C76.cB03_0

theorem C76.cB04_0 : ((List.range' 0 2048).filter (C76.connM C76.LB04)).length = 1517 := by
  decide +kernel

theorem C76.cntB04 : ((List.range' 0 2048).filter (C76.connM C76.LB04)).length = 1517 :=
  C76.cB04_0

theorem C76.cB12_0 : ((List.range' 0 1024).filter (C76.connM C76.LB12)).length = 700 := by
  decide +kernel

theorem C76.cntB12 : ((List.range' 0 1024).filter (C76.connM C76.LB12)).length = 700 :=
  C76.cB12_0

theorem C76.cB15_0 : ((List.range' 0 2048).filter (C76.connM C76.LB15)).length = 1442 := by
  decide +kernel

theorem C76.cntB15 : ((List.range' 0 2048).filter (C76.connM C76.LB15)).length = 1442 :=
  C76.cB15_0

theorem C76.cB17_0 : ((List.range' 0 2048).filter (C76.connM C76.LB17)).length = 1470 := by
  decide +kernel

theorem C76.cntB17 : ((List.range' 0 2048).filter (C76.connM C76.LB17)).length = 1470 :=
  C76.cB17_0


theorem C76.tabs_inv : ∀ k : Fin 12, ∀ x : Fin 9, C76.itabs k (C76.tabs k x) = x := by
  decide +kernel

theorem C76.tabs_inv' : ∀ k : Fin 12, ∀ x : Fin 9, C76.tabs k (C76.itabs k x) = x := by
  decide +kernel

theorem C76.tabs_adj : ∀ k : Fin 12, ∀ a b : Fin 9,
    C76.adjN (C76.tabs k a).val (C76.tabs k b).val = C76.adjN a.val b.val := by
  decide +kernel

def C76.auts (k : Fin 12) : C76.G ≃g C76.G where
  toFun := C76.tabs k
  invFun := C76.itabs k
  left_inv := C76.tabs_inv k
  right_inv := C76.tabs_inv' k
  map_rel_iff' := by
    intro a b
    show C76.adjN (C76.tabs k a).val (C76.tabs k b).val = true ↔ C76.adjN a.val b.val = true
    rw [C76.tabs_adj]

theorem C76.auts_apply (k : Fin 12) (x : Fin 9) : C76.auts k x = C76.tabs k x := rfl

def C76.repV (v : Fin 9) : Fin 9 := if v.val % 4 = 0 then 0 else 1

theorem C76.orbitV : ∀ v : Fin 9, ∃ k : Fin 12, C76.tabs k (C76.repV v) = v := by
  decide +kernel

def C76.repPairs : List (Fin 9 × Fin 9) := [(0,1),(0,3),(0,4),(1,2),(1,5),(1,7)]

theorem C76.orbitP : ∀ v u : Fin 9, v ≠ u → ∃ k : Fin 12, ∃ r ∈ C76.repPairs,
    (C76.tabs k r.1 = v ∧ C76.tabs k r.2 = u) ∨ (C76.tabs k r.1 = u ∧ C76.tabs k r.2 = v) := by
  decide +kernel

theorem C76.bTab_aut : ∀ k : Fin 12, ∀ a b : Fin 9,
    C76.bTab (C76.tabs k a) (C76.tabs k b) = C76.bTab a b := by
  decide +kernel

theorem C76.bTab_symm : ∀ a b : Fin 9, C76.bTab a b = C76.bTab b a := by decide +kernel

theorem C76.A0v : C76.A 0 = 12184 := by
  have h := C76.count C76.LA0 (fun x => x != (0 : Fin 9).val)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [C76.card_fin, show 2 ^ C76.LA0.length = 16384 from rfl, List.range_eq_range',
    C76.cntA0] at h
  rw [C76.A_sub, h, Nat.card_eq_fintype_card]
  rfl

theorem C76.A1v : C76.A 1 = 12147 := by
  have h := C76.count C76.LA1 (fun x => x != (1 : Fin 9).val)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [C76.card_fin, show 2 ^ C76.LA1.length = 16384 from rfl, List.range_eq_range',
    C76.cntA1] at h
  rw [C76.A_sub, h, Nat.card_eq_fintype_card]
  rfl

theorem C76.B01v : C76.B 0 1 = 684 := by
  have h := C76.count C76.LB01 (fun x => x != (0 : Fin 9).val && x != (1 : Fin 9).val)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [C76.card_fin, show 2 ^ C76.LB01.length = 1024 from rfl, List.range_eq_range',
    C76.cntB01] at h
  rw [C76.B_sub, h, Nat.card_eq_fintype_card]
  rfl

theorem C76.B03v : C76.B 0 3 = 1507 := by
  have h := C76.count C76.LB03 (fun x => x != (0 : Fin 9).val && x != (3 : Fin 9).val)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [C76.card_fin, show 2 ^ C76.LB03.length = 2048 from rfl, List.range_eq_range',
    C76.cntB03] at h
  rw [C76.B_sub, h, Nat.card_eq_fintype_card]
  rfl

theorem C76.B04v : C76.B 0 4 = 1524 := by
  have h := C76.count C76.LB04 (fun x => x != (0 : Fin 9).val && x != (4 : Fin 9).val)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [C76.card_fin, show 2 ^ C76.LB04.length = 2048 from rfl, List.range_eq_range',
    C76.cntB04] at h
  rw [C76.B_sub, h, Nat.card_eq_fintype_card]
  rfl

theorem C76.B12v : C76.B 1 2 = 707 := by
  have h := C76.count C76.LB12 (fun x => x != (1 : Fin 9).val && x != (2 : Fin 9).val)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [C76.card_fin, show 2 ^ C76.LB12.length = 1024 from rfl, List.range_eq_range',
    C76.cntB12] at h
  rw [C76.B_sub, h, Nat.card_eq_fintype_card]
  rfl

theorem C76.B15v : C76.B 1 5 = 1449 := by
  have h := C76.count C76.LB15 (fun x => x != (1 : Fin 9).val && x != (5 : Fin 9).val)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [C76.card_fin, show 2 ^ C76.LB15.length = 2048 from rfl, List.range_eq_range',
    C76.cntB15] at h
  rw [C76.B_sub, h, Nat.card_eq_fintype_card]
  rfl

theorem C76.B17v : C76.B 1 7 = 1477 := by
  have h := C76.count C76.LB17 (fun x => x != (1 : Fin 9).val && x != (7 : Fin 9).val)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [C76.card_fin, show 2 ^ C76.LB17.length = 2048 from rfl, List.range_eq_range',
    C76.cntB17] at h
  rw [C76.B_sub, h, Nat.card_eq_fintype_card]
  rfl

theorem C76.A_eq (v : Fin 9) : C76.A v = C76.bTab v v := by
  obtain ⟨k, hk⟩ := C76.orbitV v
  have h1 : C76.A v = C76.A (C76.repV v) := by
    conv_lhs => rw [← hk]
    rw [← C76.auts_apply, C76.A_aut]
  have h2 : C76.bTab v v = C76.bTab (C76.repV v) (C76.repV v) := by
    conv_lhs => rw [← hk]
    exact C76.bTab_aut k _ _
  rw [h1, h2]
  unfold C76.repV
  split_ifs
  · rw [C76.A0v]; rfl
  · rw [C76.A1v]; rfl

theorem C76.B_eq (v u : Fin 9) : C76.B v u = C76.bTab v u := by
  by_cases h : v = u
  · subst h
    rw [C76.B_self, C76.A_eq]
  · obtain ⟨k, r, hr, hm⟩ := C76.orbitP v u h
    have key : C76.B r.1 r.2 = C76.bTab r.1 r.2 := by
      simp only [C76.repPairs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [C76.B01v]; rfl
      · rw [C76.B03v]; rfl
      · rw [C76.B04v]; rfl
      · rw [C76.B12v]; rfl
      · rw [C76.B15v]; rfl
      · rw [C76.B17v]; rfl
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, ← C76.auts_apply, ← C76.auts_apply, C76.B_aut, C76.auts_apply,
        C76.auts_apply, C76.bTab_aut, key]
    · rw [C76.B_symm, C76.bTab_symm v u, ← h1, ← h2, ← C76.auts_apply, ← C76.auts_apply,
        C76.B_aut, C76.auts_apply, C76.auts_apply, C76.bTab_aut, key]

/-- A vertex at which the pair count from `v` is smallest. -/
def C76.ustar : Fin 9 → Fin 9 := ![1, 0, 0, 4, 2, 0, 4, 0, 1]

theorem C76.tabBound : ∀ v u : Fin 9, C76.bTab v v + C76.bTab u u ≤ C76.bTab v u + 23647 := by
  decide +kernel

theorem C76.tabTight : ∀ v : Fin 9,
    C76.bTab v v + C76.bTab (C76.ustar v) (C76.ustar v) =
      C76.bTab v (C76.ustar v) + 23647 := by
  decide +kernel

theorem C76.ecc (v : Fin 9) : sInf (Set.range (C76.pc v)) + 23647 = C76.T := by
  have hb : ∀ u, C76.T ≤ C76.pc v u + 23647 := by
    intro u
    have h := C76.ie v u
    have t := C76.tabBound v u
    rw [C76.A_eq, C76.A_eq, C76.B_eq] at h
    omega
  have hs : C76.pc v (C76.ustar v) + 23647 = C76.T := by
    have h := C76.ie v (C76.ustar v)
    have t := C76.tabTight v
    rw [C76.A_eq, C76.A_eq, C76.B_eq] at h
    omega
  obtain ⟨u0, hu0⟩ := Nat.sInf_mem (show (Set.range (C76.pc v)).Nonempty from ⟨_, ⟨v, rfl⟩⟩)
  have hle : sInf (Set.range (C76.pc v)) ≤ C76.pc v (C76.ustar v) :=
    Nat.sInf_le ⟨C76.ustar v, rfl⟩
  have h0 := hb u0
  omega

theorem C76.conn : C76.G.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun w => ?_⟩
  have r : ∀ a b : Fin 9, C76.adjN a.val b.val = true → C76.G.Reachable a b :=
    fun a b h => Adj.reachable h
  fin_cases w
  · exact Reachable.refl _
  · exact (r 0 4 (by decide)).trans (r 4 1 (by decide))
  · exact (r 0 6 (by decide)).trans (r 6 2 (by decide))
  · exact r 0 3 (by decide)
  · exact r 0 4 (by decide)
  · exact (r 0 3 (by decide)).trans (r 3 5 (by decide))
  · exact r 0 6 (by decide)
  · exact (r 0 3 (by decide)).trans (r 3 7 (by decide))
  · exact r 0 8 (by decide)

/-- Vertex `v` lies on two triangles whose other vertices are disjoint. -/
def C76.TwoTri (v : Fin 9) : Prop :=
  ∃ a b c d : Fin 9, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    C76.G.Adj v a ∧ C76.G.Adj v b ∧ C76.G.Adj a b ∧
    C76.G.Adj v c ∧ C76.G.Adj v d ∧ C76.G.Adj c d

theorem C76.tt0 : C76.TwoTri 0 := ⟨3, 6, 4, 8, by decide⟩

theorem C76.tt1 : ¬ C76.TwoTri 1 := by
  unfold C76.TwoTri
  decide +kernel

theorem C76.tt_map (σ : C76.G ≃g C76.G) (v : Fin 9) (h : C76.TwoTri v) :
    C76.TwoTri (σ v) := by
  obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨σ a, σ b, σ c, σ d, σ.injective.ne h1, σ.injective.ne h2, σ.injective.ne h3,
    σ.injective.ne h4, σ.map_adj_iff.2 h5, σ.map_adj_iff.2 h6, σ.map_adj_iff.2 h7,
    σ.map_adj_iff.2 h8, σ.map_adj_iff.2 h9, σ.map_adj_iff.2 h10⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h9 := h 9 C76.G C76.conn
  dsimp only at h9
  have hecc : ∀ v w : Fin 9, sInf (Set.range (C76.pc w)) ≤ sInf (Set.range (C76.pc v)) := by
    intro v w
    have h1 := C76.ecc v
    have h2 := C76.ecc w
    omega
  obtain ⟨σ, hσ⟩ := h9 hecc 0 1
  exact C76.tt1 (hσ ▸ C76.tt_map σ 0 C76.tt0)
