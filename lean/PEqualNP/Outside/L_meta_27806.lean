import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_27806_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma eval_eq (C : Circuit) (x : List Bool) :
    C.eval x = (C.gates.foldl stp x).getD C.output false := rfl

lemma foldl_len (gs : List Gate) (x : List Bool) :
    (gs.foldl stp x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, stp, List.length_append, List.length_cons, List.length_nil]
    omega

lemma getD_snoc {α : Type} (l : List α) (b d : α) (w : ℕ) :
    (l ++ [b]).getD w d =
      if w < l.length then l.getD w d else if w = l.length then b else d := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; simp

lemma getD_stp_eq (w : List Bool) (g : Gate) :
    (stp w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  rw [stp, getD_snoc]; simp

lemma getD_stp_lt (w : List Bool) (g : Gate) {i : ℕ} (hi : i < w.length) :
    (stp w g).getD i false = w.getD i false := by
  rw [stp, getD_snoc]; simp [hi]

lemma foldl_getD_lt (gs : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (gs.foldl stp x).getD w false = x.getD w false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih (stp x g) (by simp [stp]; omega), getD_stp_lt x g hw]

lemma oneEach_len {n m : ℕ} (u : Fin n) (v : Fin m) : (oneEach u v).length = n + m := by
  simp [oneEach]

lemma oneEach_getD_left {n m : ℕ} (u : Fin n) (v : Fin m) {k : ℕ} (hk : k < n) :
    (oneEach u v).getD k false = decide (u.val = k) := by
  unfold oneEach
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hk]), List.getElem?_ofFn]
  simp [hk, Fin.ext_iff, eq_comm]

lemma oneEach_getD_right {n m : ℕ} (u : Fin n) (v : Fin m) {k : ℕ} (hk : k < m) :
    (oneEach u v).getD (n + k) false = decide (v.val = k) := by
  unfold oneEach
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_ofFn,
    Nat.add_sub_cancel_left, List.getElem?_ofFn]
  simp [hk, Fin.ext_iff, eq_comm]

def IsInit {α : Type} (l1 l2 : List α) : Prop := ∃ r, l1 ++ r = l2

lemma isInit_rfl {α : Type} (l : List α) : IsInit l l := ⟨[], by simp⟩

lemma isInit_append {α : Type} (l1 l2 : List α) : IsInit l1 (l1 ++ l2) := ⟨l2, rfl⟩

lemma isInit_trans {α : Type} {l1 l2 l3 : List α} (h1 : IsInit l1 l2) (h2 : IsInit l2 l3) :
    IsInit l1 l3 := by
  obtain ⟨r1, rfl⟩ := h1
  obtain ⟨r2, rfl⟩ := h2
  exact ⟨r1 ++ r2, (List.append_assoc ..).symm⟩

lemma isInit_len_le {α : Type} {l1 l2 : List α} (h : IsInit l1 l2) : l1.length ≤ l2.length := by
  obtain ⟨r, rfl⟩ := h; simp

def orListAux (prev off : ℕ) : List ℕ → List Gate
  | [] => []
  | w :: ws => ⟨.or, [prev, w]⟩ :: orListAux off (off + 1) ws

def orListOut (prev off : ℕ) : List ℕ → ℕ
  | [] => prev
  | _ :: ws => orListOut off (off + 1) ws

lemma orListAux_len (prev off : ℕ) (ws : List ℕ) :
    (orListAux prev off ws).length = ws.length := by
  induction ws generalizing prev off with
  | nil => rfl
  | cons w ws ih => simp [orListAux, ih]

lemma orListAux_mono2 (prev off : ℕ) (ws : List ℕ) :
    ∀ g ∈ orListAux prev off ws,
      (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  induction ws generalizing prev off with
  | nil => intro g hg; cases hg
  | cons w ws ih =>
    intro g hg
    simp only [orListAux, List.mem_cons] at hg
    rcases hg with rfl | h
    · simp
    · exact ih off (off + 1) g h

lemma orListOut_lt (prev off : ℕ) (ws : List ℕ) (hp : prev < off) :
    orListOut prev off ws < off + ws.length := by
  induction ws generalizing prev off with
  | nil => simpa [orListOut] using hp
  | cons w ws ih =>
    have h := ih off (off + 1) (by omega)
    simp only [orListOut, List.length_cons] at h ⊢
    omega

lemma orListAux_eval (ws : List ℕ) :
    ∀ (prev : ℕ) (curW : List Bool),
      prev < curW.length →
      (∀ u ∈ ws, u < curW.length) →
      ((orListAux prev curW.length ws).foldl stp curW).getD (orListOut prev curW.length ws) false =
        (curW.getD prev false || ws.any (fun u => curW.getD u false)) := by
  induction ws with
  | nil =>
    intro prev curW _ _
    simp [orListAux, orListOut]
  | cons w ws ih =>
    intro prev curW hprev hws
    simp only [orListAux, orListOut, List.foldl_cons]
    set curW' := stp curW ⟨.or, [prev, w]⟩
    have hlen' : curW'.length = curW.length + 1 := by simp [curW', stp]
    have hw_lt : w < curW.length := hws w (List.mem_cons_self ..)
    have hws' : ∀ u ∈ ws, u < curW'.length := fun u hu => by
      have := hws u (List.mem_cons_of_mem w hu); omega
    have hstep := ih curW.length curW' (by omega) hws'
    rw [hlen'] at hstep
    rw [hstep]
    have hcur_eq : curW'.getD curW.length false = (curW.getD prev false || curW.getD w false) := by
      rw [getD_stp_eq]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
    have hany : ws.any (fun u => curW'.getD u false) = ws.any (fun u => curW.getD u false) := by
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨u, hu, hv⟩
        exact ⟨u, hu, by rwa [getD_stp_lt curW _ (hws u (List.mem_cons_of_mem w hu))] at hv⟩
      · rintro ⟨u, hu, hv⟩
        exact ⟨u, hu, by rwa [getD_stp_lt curW _ (hws u (List.mem_cons_of_mem w hu))]⟩
    rw [hcur_eq, hany, Bool.or_assoc]
    rfl

def orNonempty (ws : List ℕ) (off : ℕ) : List Gate × ℕ :=
  match ws with
  | [] => ([], 0)
  | w0 :: rest => (orListAux w0 off rest, orListOut w0 off rest)

lemma orNonempty_len (ws : List ℕ) (off : ℕ) (hne : ws ≠ []) :
    (orNonempty ws off).1.length = ws.length - 1 := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons w0 rest => simp [orNonempty, orListAux_len]

lemma orNonempty_mono2 (ws : List ℕ) (off : ℕ) :
    ∀ g ∈ (orNonempty ws off).1,
      (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  cases ws with
  | nil => intro g hg; cases hg
  | cons w0 rest => exact orListAux_mono2 w0 off rest

lemma orNonempty_out_lt (ws : List ℕ) (off : ℕ) (hne : ws ≠ []) (hlt : ∀ u ∈ ws, u < off) :
    (orNonempty ws off).2 < off + (ws.length - 1) := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons w0 rest =>
    simpa [orNonempty] using orListOut_lt w0 off rest (hlt w0 (List.mem_cons_self ..))

lemma orNonempty_eval (ws : List ℕ) (curW : List Bool) (hne : ws ≠ [])
    (hlt : ∀ u ∈ ws, u < curW.length) :
    ((orNonempty ws curW.length).1.foldl stp curW).getD (orNonempty ws curW.length).2 false =
      ws.any (fun u => curW.getD u false) := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons w0 rest =>
    simpa [orNonempty, List.any_cons] using
      orListAux_eval rest w0 curW (hlt w0 (List.mem_cons_self ..))
        (fun u hu => hlt u (List.mem_cons_of_mem w0 hu))

def isOrPair (a b : ℕ) (g : Gate) : Bool :=
  match g.op with
  | .or => decide (g.inputs = [a, b])
  | _ => false

lemma isOrPair_iff (a b : ℕ) (g : Gate) :
    isOrPair a b g = true ↔ g.op = GateOp.or ∧ g.inputs = [a, b] := by
  cases hop : g.op <;> simp [isOrPair, hop]

def findMix {n m k : ℕ} (x : Fin k ↪ Fin n) (y : Fin k ↪ Fin m) (g : Gate) : Option (Fin k) :=
  (List.finRange k).find? (fun h => isOrPair (x h).val (n + (y h).val) g)

lemma findMix_some {n m k : ℕ} (x : Fin k ↪ Fin n) (y : Fin k ↪ Fin m) (g : Gate) (h : Fin k)
    (hf : findMix x y g = some h) :
    g.op = GateOp.or ∧ g.inputs = [(x h).val, n + (y h).val] := by
  have hp := List.find?_some hf
  exact (isOrPair_iff _ _ g).mp hp

lemma findMix_of_eq {n m k : ℕ} (x : Fin k ↪ Fin n) (y : Fin k ↪ Fin m) (g : Gate) (h : Fin k)
    (hop : g.op = GateOp.or) (hin : g.inputs = [(x h).val, n + (y h).val]) :
    findMix x y g = some h := by
  have hmem : h ∈ List.finRange k := List.mem_finRange h
  have hpred : isOrPair (x h).val (n + (y h).val) g = true := (isOrPair_iff _ _ g).mpr ⟨hop, hin⟩
  have hex : (findMix x y g).isSome = true := by
    rw [findMix, List.find?_isSome]
    exact ⟨h, hmem, hpred⟩
  obtain ⟨h', hh'⟩ := Option.isSome_iff_exists.mp hex
  have hspec := findMix_some x y g h' hh'
  have hin_eq : [(x h').val, n + (y h').val] = [(x h).val, n + (y h).val] := hspec.2.symm.trans hin
  have hxval : (x h').val = (x h).val := by injection hin_eq
  have hxeq : x h' = x h := Fin.ext hxval
  have heq : h' = h := x.injective hxeq
  subst heq
  exact hh'

def transStep {n m k : ℕ} (x : Fin k ↪ Fin n) (y : Fin k ↪ Fin m)
    (st : List ℕ × List Gate) (g : Gate) : List ℕ × List Gate :=
  match findMix x y g with
  | some h => (st.1 ++ [n + m + 1 + h.val], st.2)
  | none =>
    let g' : Gate := ⟨g.op, g.inputs.map (fun a => st.1.getD a 0)⟩
    (st.1 ++ [n + m + st.2.length], st.2 ++ [g'])

lemma transStep_len {n m k : ℕ} (x : Fin k ↪ Fin n) (y : Fin k ↪ Fin m)
    (st : List ℕ × List Gate) (g : Gate) :
    (transStep x y st g).1.length = st.1.length + 1 := by
  unfold transStep
  cases findMix x y g <;> simp

lemma transStep_isInit {n m k : ℕ} (x : Fin k ↪ Fin n) (y : Fin k ↪ Fin m)
    (st : List ℕ × List Gate) (g : Gate) :
    IsInit st.2 (transStep x y st g).2 := by
  unfold transStep
  cases findMix x y g
  · exact isInit_append _ _
  · exact isInit_rfl _

lemma trans_foldl_isInit {n m k : ℕ} (x : Fin k ↪ Fin n) (y : Fin k ↪ Fin m)
    (gs : List Gate) (st : List ℕ × List Gate) :
    IsInit st.2 (gs.foldl (transStep x y) st).2 := by
  induction gs generalizing st with
  | nil => exact isInit_rfl _
  | cons g gs ih => exact isInit_trans (transStep_isInit x y st g) (ih _)

lemma trans_foldl_count {n m k : ℕ} (x : Fin k ↪ Fin n) (y : Fin k ↪ Fin m)
    (gs : List Gate) :
    ∀ st : List ℕ × List Gate,
      (gs.foldl (transStep x y) st).2.length + (gs.filterMap (findMix x y)).length =
        st.2.length + gs.length := by
  induction gs with
  | nil => intro st; simp
  | cons g gs ih =>
    intro st
    simp only [List.foldl_cons, List.filterMap_cons, List.length_cons]
    have h := ih (transStep x y st g)
    cases hf : findMix x y g with
    | none =>
      have hst : transStep x y st g = (st.1 ++ [n + m + st.2.length], st.2 ++ [⟨g.op, g.inputs.map (fun a => st.1.getD a 0)⟩]) := by
        simp [transStep, hf]
      rw [hst] at h ⊢
      simp only [List.length_append, List.length_singleton] at h ⊢
      omega
    | some idx =>
      have hst : transStep x y st g = (st.1 ++ [n + m + 1 + idx.val], st.2) := by
        simp [transStep, hf]
      rw [hst] at h ⊢
      simp only [List.length_cons] at h ⊢
      omega

lemma trans_foldl_mono2 {n m k : ℕ} (x : Fin k ↪ Fin n) (y : Fin k ↪ Fin m)
    (gs : List Gate)
    (hgs : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ st : List ℕ × List Gate,
      (∀ g' ∈ st.2, (g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧ g'.inputs.length ≤ 2) →
      ∀ g' ∈ (gs.foldl (transStep x y) st).2,
        (g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧ g'.inputs.length ≤ 2 := by
  induction gs with
  | nil => intro st h; exact h
  | cons g gs ih =>
    intro st h
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg'))
    unfold transStep
    cases findMix x y g with
    | some _ => exact h
    | none =>
      intro g' hg'
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with hmem | rfl
      · exact h g' hmem
      · have hg := hgs g (List.mem_cons_self ..)
        exact ⟨hg.1, by simp [hg.2]⟩

lemma eval_rel (R : Bool → Bool → Prop)
    (hAnd : ∀ a1 b1 a2 b2, R a1 a2 → R b1 b2 → R (a1 && b1) (a2 && b2))
    (hOr : ∀ a1 b1 a2 b2, R a1 a2 → R b1 b2 → R (a1 || b1) (a2 || b2))
    (hrefl : ∀ b, R b b)
    (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (l1 l2 : List Bool) (hrel : List.Forall₂ R l1 l2) :
    R (op.eval l1) (op.eval l2) := by
  rcases hop with rfl | rfl
  · induction hrel with
    | nil => exact hrefl true
    | cons h _ ih =>
      simp only [GateOp.eval, List.all_cons, id_eq] at ih ⊢
      exact hAnd _ _ _ _ h ih
  · induction hrel with
    | nil => exact hrefl false
    | cons h _ ih =>
      simp only [GateOp.eval, List.any_cons, id_eq] at ih ⊢
      exact hOr _ _ _ _ h ih

lemma trans_foldl_rel {n m k : ℕ} (x : Fin k ↪ Fin n) (y : Fin k ↪ Fin m)
    (a : Fin n) (b : Fin m)
    (R : Bool → Bool → Prop)
    (hAnd : ∀ a1 b1 a2 b2, R a1 a2 → R b1 b2 → R (a1 && b1) (a2 && b2))
    (hOr : ∀ a1 b1 a2 b2, R a1 a2 → R b1 b2 → R (a1 || b1) (a2 || b2))
    (hrefl : ∀ c, R c c)
    (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ (st : List ℕ × List Gate) (oldW newW : List Bool),
      oldW.length = st.1.length →
      newW.length = n + m + st.2.length →
      n + m ≤ oldW.length →
      (∀ t < n + m, oldW.getD t false = (oneEach a b).getD t false) →
      (∀ h : Fin k, n + m + 1 + h.val < newW.length ∧
        newW.getD (n + m + 1 + h.val) false = (decide (a = x h) || decide (b = y h))) →
      (∀ i < st.1.length, st.1.getD i 0 < newW.length) →
      (∀ (j : ℕ) (g : Gate), gs[j]? = some g → ∀ w ∈ g.inputs, w < st.1.length + j) →
      (∀ i < st.1.length, R (oldW.getD i false) (newW.getD (st.1.getD i 0) false)) →
      let res := gs.foldl (transStep x y) st
      res.1.length = st.1.length + gs.length ∧
      (∀ i < res.1.length, R ((gs.foldl stp oldW).getD i false)
        (((res.2.drop st.2.length).foldl stp newW).getD (res.1.getD i 0) false)) := by
  induction gs with
  | nil =>
    intro st oldW newW _ _ _ _ _ _ _ hR
    exact ⟨by simp, fun i hi => by simpa using hR i hi⟩
  | cons g gs ih =>
    intro st oldW newW hold hnew hnm hin hmix hbound hread hR
    have hg_op : g.op = GateOp.and ∨ g.op = GateOp.or := hgs g (List.mem_cons_self ..)
    have hg_read : ∀ w ∈ g.inputs, w < st.1.length := fun w hw => by
      simpa using hread 0 g rfl w hw
    set st1 := transStep x y st g
    have hst1_len : st1.1.length = st.1.length + 1 := transStep_len x y st g
    have hinit1 : IsInit st.2 st1.2 := transStep_isInit x y st g
    have hinit_res : IsInit st1.2 (gs.foldl (transStep x y) st1).2 := trans_foldl_isInit x y gs st1
    set midW := (st1.2.drop st.2.length).foldl stp newW
    have hmid_len : midW.length = n + m + st1.2.length := by
      have hle : st.2.length ≤ st1.2.length := isInit_len_le hinit1
      simp only [midW, foldl_len, hnew, List.length_drop]
      omega
    have hold1_len : (stp oldW g).length = st1.1.length := by
      simp [stp, hold, hst1_len]
    have hin1 : ∀ t < n + m, (stp oldW g).getD t false = (oneEach a b).getD t false := by
      intro t ht
      rw [getD_stp_lt oldW g (by omega), hin t ht]
    have hmix1 : ∀ h : Fin k, n + m + 1 + h.val < midW.length ∧
        midW.getD (n + m + 1 + h.val) false = (decide (a = x h) || decide (b = y h)) := by
      intro h
      have hm := hmix h
      refine ⟨by have := isInit_len_le hinit1; omega, ?_⟩
      rw [foldl_getD_lt _ _ _ hm.1, hm.2]
    have hstep_b_r : (∀ i < st1.1.length, st1.1.getD i 0 < midW.length) ∧
        (∀ i < st1.1.length, R ((stp oldW g).getD i false) (midW.getD (st1.1.getD i 0) false)) := by
      cases hf : findMix x y g with
      | some h =>
        have hst1_eq : st1 = (st.1 ++ [n + m + 1 + h.val], st.2) := by
          simp [st1, transStep, hf]
        have hmid_eq : midW = newW := by simp [midW, hst1_eq]
        have hspec := findMix_some x y g h hf
        constructor
        · intro i hi
          rw [hst1_eq] at hi ⊢
          rw [hmid_eq, getD_snoc]
          split_ifs with h1 h2
          · exact hbound i h1
          · exact (hmix h).1
          · simp at hi; omega
        · intro i hi
          rw [hst1_eq] at hi ⊢
          rw [hmid_eq]
          rw [getD_snoc]
          split_ifs with h1 h2
          · rw [getD_stp_lt oldW g (by omega)]
            exact hR i h1
          · subst h2
            rw [← hold, getD_stp_eq, hspec.1, hspec.2]
            simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
              id_eq, Bool.or_false]
            have hx_lt : (x h).val < n := (x h).isLt
            have hy_lt : (y h).val < m := (y h).isLt
            rw [hin (x h).val (by omega), hin (n + (y h).val) (by omega),
              oneEach_getD_left a b hx_lt, oneEach_getD_right a b hy_lt, (hmix h).2]
            have heq1 : decide (a.val = (x h).val) = decide (a = x h) := by simp [Fin.ext_iff]
            have heq2 : decide (b.val = (y h).val) = decide (b = y h) := by simp [Fin.ext_iff]
            rw [heq1, heq2]
            exact hrefl _
          · simp at hi; omega
      | none =>
        let g' : Gate := ⟨g.op, g.inputs.map (fun w => st.1.getD w 0)⟩
        have hst1_eq : st1 = (st.1 ++ [n + m + st.2.length], st.2 ++ [g']) := by
          simp [st1, transStep, hf, g']
        have hmid_eq : midW = stp newW g' := by
          simp [midW, hst1_eq]
        constructor
        · intro i hi
          rw [hst1_eq] at hi ⊢
          rw [hmid_eq, getD_snoc]
          simp only [stp, List.length_append, List.length_singleton]
          split_ifs with h1 h2
          · have := hbound i h1; omega
          · omega
          · simp at hi; omega
        · intro i hi
          rw [hst1_eq] at hi ⊢
          rw [hmid_eq]
          rw [getD_snoc]
          split_ifs with h1 h2
          · rw [getD_stp_lt oldW g (by omega), getD_stp_lt newW g' (hbound i h1)]
            exact hR i h1
          · subst h2
            rw [← hold, getD_stp_eq, ← hnew, getD_stp_eq]
            have hfor : List.Forall₂ R (g.inputs.map fun w => oldW.getD w false)
                (g'.inputs.map fun w => newW.getD w false) := by
              simp only [g', List.map_map]
              have haux : ∀ (l : List ℕ), (∀ w ∈ l, w < st.1.length) →
                  List.Forall₂ R (l.map fun w => oldW.getD w false)
                    (l.map ((fun w => newW.getD w false) ∘ fun w => st.1.getD w 0)) := by
                intro l
                induction l with
                | nil => intro _; exact .nil
                | cons w tl ihtl =>
                  intro htl
                  exact .cons (hR w (htl w (List.mem_cons_self ..)))
                    (ihtl fun w' hw' => htl w' (List.mem_cons_of_mem w hw'))
              exact haux g.inputs hg_read
            exact eval_rel R hAnd hOr hrefl g.op hg_op _ _ hfor
          · simp at hi; omega
    have hread1 : ∀ (j : ℕ) (g2 : Gate), gs[j]? = some g2 → ∀ w ∈ g2.inputs, w < st1.1.length + j := by
      intro j g2 hj w hw
      have := hread (j + 1) g2 (by simpa using hj) w hw
      omega
    have htail := ih (fun g2 hg2 => hgs g2 (List.mem_cons_of_mem g hg2))
      st1 (stp oldW g) midW hold1_len hmid_len (by simp [stp]; omega)
      hin1 hmix1 hstep_b_r.1 hread1 hstep_b_r.2
    have ht1 : (gs.foldl (transStep x y) st1).1.length = st1.1.length + gs.length := htail.1
    refine ⟨by simp only [List.foldl_cons, List.length_cons]; change (gs.foldl (transStep x y) st1).1.length = _; omega, ?_⟩
    intro i hi
    have hcomb : (gs.foldl (transStep x y) st1).2.drop st.2.length =
        st1.2.drop st.2.length ++ (gs.foldl (transStep x y) st1).2.drop st1.2.length := by
      obtain ⟨r1, hr1⟩ := hinit1
      obtain ⟨r2, hr2⟩ := hinit_res
      rw [← hr2, ← hr1, List.append_assoc]
      simp
    simp only [List.foldl_cons] at hi ⊢
    change R ((gs.foldl stp (stp oldW g)).getD i false)
      ((((gs.foldl (transStep x y) st1).2.drop st.2.length).foldl stp newW).getD
        ((gs.foldl (transStep x y) st1).1.getD i 0) false)
    rw [hcomb, List.foldl_append]
    exact htail.2 i hi

lemma list_filter_finRange_len {n : ℕ} (S : Finset (Fin n)) :
    ((List.finRange n).filter (fun i => decide (i ∉ S))).length = n - S.card := by
  have hnd : ((List.finRange n).filter (fun i => decide (i ∉ S))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have heq : ((List.finRange n).filter (fun i => decide (i ∉ S))).toFinset = Finset.univ \ S := by
    ext i
    simp
  rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 800000 in
lemma main_proof (n m k : ℕ) (A : Fin n → Fin m → Bool) (u : Fin n) (v : Fin m)
    (x : Fin k ↪ Fin n) (y : Fin k ↪ Fin m) (C : Circuit)
    (hk1 : 1 ≤ k) (hkn : k + 2 ≤ n) (hkm : k + 2 ≤ m)
    (hFan : FanInTwo C) (hRB : ReadsBack (n + m) C) (hRep : Represents A C)
    (hg0 : C.gates[0]? = some ⟨GateOp.or, [u.val, n + v.val]⟩)
    (hg1 : C.gates[1]? = some ⟨GateOp.not, [n + m]⟩)
    (hpos : ∀ g ∈ C.gates.drop 2, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hmix : ∀ h, x h ≠ u ∧ y h ≠ v ∧ A (x h) v = true ∧ A u (y h) = true ∧
      ∃ g ∈ C.gates.drop 2, g.op = GateOp.or ∧ g.inputs = [(x h).val, n + (y h).val]) :
    RepSizeAtMost A (C.size + (n + m - (4 + k))) := by
  have hC_ge2 : 2 ≤ C.gates.length := by
    by_contra hlt
    rw [List.getElem?_eq_none (by omega)] at hg1
    cases hg1
  let rest := C.gates.drop 2
  have hC_eq : C.gates =
      ⟨GateOp.or, [u.val, n + v.val]⟩ :: ⟨GateOp.not, [n + m]⟩ :: rest := by
    cases h0 : C.gates with
    | nil => simp [h0] at hg0
    | cons a l1 =>
      cases h1 : l1 with
      | nil => simp [h0, h1] at hg1
      | cons b l2 =>
        simp only [h0, h1, List.getElem?_cons_zero, Option.some.injEq] at hg0
        simp only [h0, h1, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hg1
        subst hg0; subst hg1
        simp [rest, h0, h1]
  have hrest_len : rest.length = C.gates.length - 2 := by simp [rest]
  let N := n + m
  let g0 : Gate := ⟨GateOp.or, [u.val, n + v.val]⟩
  let mixGs : List Gate := List.ofFn (fun h : Fin k => ⟨GateOp.or, [(x h).val, n + (y h).val]⟩)
  let wsQ : List ℕ := List.ofFn (fun h : Fin k => N + 1 + h.val)
  have hwsQ_len : wsQ.length = k := by simp [wsQ]
  have hwsQ_ne : wsQ ≠ [] := by intro h; rw [h] at hwsQ_len; simp at hwsQ_len; omega
  let qPair := orNonempty wsQ (N + 1 + k)
  let qGs := qPair.1
  let wQ := qPair.2
  have hqGs_len : qGs.length = k - 1 := by
    simpa [qGs, qPair, hwsQ_len] using orNonempty_len wsQ (N + 1 + k) hwsQ_ne
  let xs : Finset (Fin n) := insert u (Finset.univ.image x)
  have hxs_card : xs.card = k + 1 := by
    have hu_not : u ∉ Finset.univ.image x := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro h; exact (hmix h).1
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_image_of_injective _ x.injective,
      Finset.card_univ, Fintype.card_fin]
  let L_fin : List (Fin n) := (List.finRange n).filter (fun i => decide (i ∉ xs))
  let L_rem : List ℕ := L_fin.map Fin.val
  have hL_len : L_rem.length = n - (k + 1) := by
    simp only [L_rem, List.length_map, L_fin, list_filter_finRange_len, hxs_card]
  have hL_ne : L_rem ≠ [] := by intro h; rw [h] at hL_len; simp at hL_len; omega
  let offL := N + 2 * k
  let lPair := orNonempty L_rem offL
  let lGs := lPair.1
  let wL := lPair.2
  have hlGs_len : lGs.length = n - k - 2 := by
    have h : lGs.length = L_rem.length - 1 := orNonempty_len L_rem offL hL_ne
    rw [hL_len] at h
    exact h
  let ys : Finset (Fin m) := insert v (Finset.univ.image y)
  have hys_card : ys.card = k + 1 := by
    have hv_not : v ∉ Finset.univ.image y := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro h; exact (hmix h).2.1
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective _ y.injective,
      Finset.card_univ, Fintype.card_fin]
  let R_fin : List (Fin m) := (List.finRange m).filter (fun j => decide (j ∉ ys))
  let R_rem : List ℕ := R_fin.map (fun j => n + j.val)
  have hR_len : R_rem.length = m - (k + 1) := by
    simp only [R_rem, List.length_map, R_fin, list_filter_finRange_len, hys_card]
  have hR_ne : R_rem ≠ [] := by intro h; rw [h] at hR_len; simp at hR_len; omega
  let offR := N + 2 * k + (n - k - 2)
  let rPair := orNonempty R_rem offR
  let rGs := rPair.1
  let wR := rPair.2
  have hrGs_len : rGs.length = m - k - 2 := by
    have h : rGs.length = R_rem.length - 1 := orNonempty_len R_rem offR hR_ne
    rw [hR_len] at h
    exact h
  let wAnd := N + 2 * k + (n - k - 2) + (m - k - 2)
  let wSub := wAnd + 1
  let finGs : List Gate := [⟨GateOp.and, [wL, wR]⟩, ⟨GateOp.or, [wQ, wAnd]⟩]
  let headGs : List Gate := [g0] ++ mixGs ++ qGs ++ lGs ++ rGs ++ finGs
  have hhead_len : headGs.length = n + m - 2 := by
    have hmix_len : mixGs.length = k := by simp [mixGs]
    simp only [headGs, List.length_append, List.length_cons, List.length_nil,
      hmix_len, hqGs_len, hlGs_len, hrGs_len, finGs]
    omega
  have hwQ_lt : wQ < N + 2 * k := by
    have h : wQ < N + 1 + k + (wsQ.length - 1) := orNonempty_out_lt wsQ (N + 1 + k) hwsQ_ne (by
      intro w hw
      simp only [wsQ, List.mem_ofFn] at hw
      rcases hw with ⟨h, rfl⟩
      have := h.isLt; omega)
    rw [hwsQ_len] at h
    omega
  have hwL_lt : wL < offR := by
    have h : wL < offL + (L_rem.length - 1) := orNonempty_out_lt L_rem offL hL_ne (by
      intro w hw
      simp only [L_rem, List.mem_map] at hw
      rcases hw with ⟨i, _, rfl⟩
      have := i.isLt; omega)
    rw [hL_len] at h
    omega
  have hwR_lt : wR < wAnd := by
    have h : wR < offR + (R_rem.length - 1) := orNonempty_out_lt R_rem offR hR_ne (by
      intro w hw
      simp only [R_rem, List.mem_map] at hw
      rcases hw with ⟨j, _, rfl⟩
      have := j.isLt; omega)
    rw [hR_len] at h
    omega
  have hhead_mono2 : ∀ g ∈ headGs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    simp only [headGs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ((((rfl | h) | h) | h) | h) | h
    · simp [g0]
    · simp only [mixGs, List.mem_ofFn] at h
      rcases h with ⟨_, rfl⟩; simp
    · exact orNonempty_mono2 wsQ (N + 1 + k) g h
    · exact orNonempty_mono2 L_rem offL g h
    · exact orNonempty_mono2 R_rem offR g h
    · simp only [finGs, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp
  let env0 : List ℕ := List.range (N + 1) ++ [wSub]
  have henv0_len : env0.length = N + 2 := by simp [env0]
  have henv0_lt : ∀ i < N + 1, env0.getD i 0 = i := by
    intro i hi
    simp only [env0, getD_snoc, List.length_range, hi, ite_true]
    rw [List.getD_eq_getElem?_getD, List.getElem?_range hi]
    rfl
  have henv0_sub : env0.getD (N + 1) 0 = wSub := by
    simp [env0]
  have henv0_bound : ∀ i < env0.length, env0.getD i 0 < N + headGs.length := by
    intro i hi
    by_cases h1 : i < N + 1
    · rw [henv0_lt i h1]; omega
    · have : i = N + 1 := by omega
      subst this
      rw [henv0_sub]; omega
  let res := rest.foldl (transStep x y) (env0, headGs)
  have hrest_mono : ∀ g ∈ rest, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have hmemC : g ∈ C.gates := List.mem_of_mem_drop hg
    exact ⟨hpos g hg, (hFan g hmemC).2⟩
  have hres_mono : Monotone2 ⟨res.2, res.1.getD C.output 0⟩ := by
    intro g hg
    have h := trans_foldl_mono2 x y rest hrest_mono (env0, headGs) hhead_mono2 g hg
    exact ⟨by simpa using h.1, h.2⟩
  have hdrop_ge_k : k ≤ (rest.filterMap (findMix x y)).length := by
    have hsub : (Finset.univ : Finset (Fin k)) ⊆ (rest.filterMap (findMix x y)).toFinset := by
      intro h _
      rw [List.mem_toFinset, List.mem_filterMap]
      obtain ⟨_, _, _, _, g, hg_mem, hg_op, hg_in⟩ := hmix h
      exact ⟨g, hg_mem, findMix_of_eq x y g h hg_op hg_in⟩
    have hc1 := Finset.card_le_card hsub
    have hc2 := List.toFinset_card_le (rest.filterMap (findMix x y))
    rw [Finset.card_univ, Fintype.card_fin] at hc1
    omega
  have hres_size : res.2.length ≤ C.size + (n + m - (4 + k)) := by
    have hcnt : res.2.length + (rest.filterMap (findMix x y)).length = headGs.length + rest.length :=
      trans_foldl_count x y rest (env0, headGs)
    simp only [Circuit.size] at *
    omega
  have hCout_lt : C.output < N + C.gates.length := by
    by_contra hge
    let h0 : Fin k := ⟨0, by omega⟩
    have htrue : A (x h0) v = true := (hmix h0).2.2.1
    have hval := hRep (x h0) v
    rw [eval_eq, List.getD_eq_default _ _ (by rw [foldl_len, oneEach_len]; omega)] at hval
    rw [htrue] at hval
    cases hval
  have hrest_read : ∀ (j : ℕ) (g : Gate), rest[j]? = some g → ∀ w ∈ g.inputs, w < env0.length + j := by
    intro j g hj w hw
    have hjC : C.gates[2 + j]? = some g := by simpa [rest, List.getElem?_drop] using hj
    have hjlt : 2 + j < C.gates.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hjC
      cases hjC
    have hgat : gateAt C (2 + j) = g := by
      unfold gateAt
      rw [List.getD_eq_getElem?_getD, hjC]
      rfl
    have hrb := hRB (2 + j) hjlt w (by rwa [hgat])
    omega
  refine ⟨⟨res.2, res.1.getD C.output 0⟩, hres_mono, hres_size, ?_⟩
  intro a b
  set x0 := oneEach a b
  have hx0_len : x0.length = N := oneEach_len a b
  set oldW0 := ([g0, ⟨GateOp.not, [N]⟩] : List Gate).foldl stp x0
  have holdW0_len : oldW0.length = env0.length := by simp only [oldW0, foldl_len, hx0_len, henv0_len, List.length_cons, List.length_nil]
  have holdW0_in : ∀ t < N, oldW0.getD t false = x0.getD t false := by
    intro t ht
    exact foldl_getD_lt _ _ _ (by omega)
  have holdW0_g0 : oldW0.getD N false = (decide (a = u) || decide (b = v)) := by
    simp only [oldW0, List.foldl_cons, List.foldl_nil]
    set wA := stp x0 g0
    have hwAlen : wA.length = N + 1 := by simp [wA, stp, hx0_len]
    rw [getD_stp_lt wA _ (by omega)]
    rw [← hx0_len, getD_stp_eq]
    simp only [g0, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
      id_eq, Bool.or_false]
    rw [oneEach_getD_left a b u.isLt, oneEach_getD_right a b v.isLt]
    simp [Fin.ext_iff]
  have holdW0_g1 : oldW0.getD (N + 1) false = !(decide (a = u) || decide (b = v)) := by
    simp only [oldW0, List.foldl_cons, List.foldl_nil]
    set wA := stp x0 g0
    have hwAlen : wA.length = N + 1 := by simp [wA, stp, hx0_len]
    rw [show N + 1 = wA.length by omega, getD_stp_eq]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
    have hwA_N : wA.getD N false = (decide (a = u) || decide (b = v)) := by
      rw [← hx0_len, getD_stp_eq]
      simp only [g0, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
        id_eq, Bool.or_false]
      rw [oneEach_getD_left a b u.isLt, oneEach_getD_right a b v.isLt]
      simp [Fin.ext_iff]
    rw [hwA_N]
  set w1 := ([g0] : List Gate).foldl stp x0
  have hw1_len : w1.length = N + 1 := by simp only [w1, foldl_len, hx0_len, List.length_cons, List.length_nil]
  have hw1_g0 : w1.getD N false = (decide (a = u) || decide (b = v)) := by
    simp only [w1, List.foldl_cons, List.foldl_nil]
    rw [← hx0_len, getD_stp_eq]
    simp only [g0, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
      id_eq, Bool.or_false]
    rw [oneEach_getD_left a b u.isLt, oneEach_getD_right a b v.isLt]
    simp [Fin.ext_iff]
  set w2 := mixGs.foldl stp w1
  have hw2_len : w2.length = N + 1 + k := by
    simp [w2, foldl_len, hw1_len, mixGs]
  have hw2_mix : ∀ h : Fin k, w2.getD (N + 1 + h.val) false = (decide (a = x h) || decide (b = y h)) := by
    have hgen : ∀ (t : ℕ) (ht : t ≤ k) (h : Fin k), h.val < t →
        ((mixGs.take t).foldl stp w1).getD (N + 1 + h.val) false = (decide (a = x h) || decide (b = y h)) := by
      intro t
      induction t with
      | zero => intro _ _ hh; omega
      | succ t ih =>
        intro ht h hh
        have hlt_m : t < mixGs.length := by simp [mixGs]; omega
        have htake : mixGs.take (t + 1) = mixGs.take t ++ [mixGs[t]] := List.take_succ_eq_append_getElem hlt_m
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set wPre := (mixGs.take t).foldl stp w1
        have hwPre_len : wPre.length = N + 1 + t := by
          simp [wPre, foldl_len, hw1_len, mixGs, Nat.min_eq_left (by omega : t ≤ k)]
        by_cases hht : h.val < t
        · rw [getD_stp_lt wPre _ (by omega)]
          exact ih (by omega) h hht
        · have heq_t : h.val = t := by omega
          rw [show N + 1 + h.val = wPre.length by omega, getD_stp_eq]
          have hgat : mixGs[t] = ⟨GateOp.or, [(x h).val, n + (y h).val]⟩ := by
            have hh_eq : (⟨t, by omega⟩ : Fin k) = h := Fin.ext heq_t.symm
            simp [mixGs, hh_eq]
          rw [hgat]
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
            id_eq, Bool.or_false]
          have hpre_in : ∀ q < N, wPre.getD q false = x0.getD q false := by
            intro q hq
            rw [foldl_getD_lt _ _ _ (by omega), foldl_getD_lt _ _ _ (by omega)]
          rw [hpre_in (x h).val (by have := (x h).isLt; omega),
              hpre_in (n + (y h).val) (by have := (y h).isLt; omega),
              oneEach_getD_left a b (x h).isLt, oneEach_getD_right a b (y h).isLt]
          simp [Fin.ext_iff]
    intro h
    have := hgen k (le_refl k) h h.isLt
    have htk : mixGs.take k = mixGs := List.take_of_length_le (by simp [mixGs])
    rw [htk] at this
    exact this
  set w3 := qGs.foldl stp w2
  have hw3_len : w3.length = offL := by
    simp only [w3, foldl_len, hw2_len, hqGs_len, offL]
    omega
  have hw3_Q : w3.getD wQ false = decide (∃ h : Fin k, a = x h ∨ b = y h) := by
    have h := orNonempty_eval wsQ w2 hwsQ_ne (by
      intro w hw
      simp only [wsQ, List.mem_ofFn] at hw
      rcases hw with ⟨h, rfl⟩
      rw [hw2_len]; have := h.isLt; omega)
    rw [hw2_len] at h
    change w3.getD wQ false = _
    rw [h]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, wsQ, List.mem_ofFn, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨h, rfl⟩, hv⟩
      rw [hw2_mix h] at hv
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hv
      exact ⟨h, hv⟩
    · rintro ⟨h, hv⟩
      refine ⟨N + 1 + h.val, ⟨h, rfl⟩, ?_⟩
      rw [hw2_mix h]
      simp [hv]
  set w4 := lGs.foldl stp w3
  have hw4_len : w4.length = offR := by
    simp only [w4, foldl_len, hw3_len, hlGs_len, offR, offL]
  have hw3_in : ∀ q < N, w3.getD q false = x0.getD q false := by
    intro q hq
    rw [foldl_getD_lt _ _ _ (by omega), foldl_getD_lt _ _ _ (by omega), foldl_getD_lt _ _ _ (by omega)]
  have hw4_L : w4.getD wL false = decide (a ∉ xs) := by
    have h := orNonempty_eval L_rem w3 hL_ne (by
      intro w hw
      simp only [L_rem, List.mem_map] at hw
      rcases hw with ⟨i, _, rfl⟩
      rw [hw3_len]; have := i.isLt; omega)
    rw [hw3_len] at h
    change w4.getD wL false = _
    rw [h]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, L_rem, List.mem_map, L_fin, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hv⟩
      rw [hw3_in i.val (by have := i.isLt; omega), oneEach_getD_left a b i.isLt] at hv
      have hae : a = i := Fin.ext (of_decide_eq_true hv)
      rwa [hae]
    · intro ha
      refine ⟨a.val, ⟨a, ha, rfl⟩, ?_⟩
      rw [hw3_in a.val (by have := a.isLt; omega), oneEach_getD_left a b a.isLt]
      simp
  set w5 := rGs.foldl stp w4
  have hw5_len : w5.length = wAnd := by
    simp only [w5, foldl_len, hw4_len, hrGs_len, wAnd, offR]
  have hw4_in : ∀ q < N, w4.getD q false = x0.getD q false := by
    intro q hq
    rw [foldl_getD_lt _ _ _ (by omega), hw3_in q hq]
  have hw5_R : w5.getD wR false = decide (b ∉ ys) := by
    have h := orNonempty_eval R_rem w4 hR_ne (by
      intro w hw
      simp only [R_rem, List.mem_map] at hw
      rcases hw with ⟨j, _, rfl⟩
      rw [hw4_len]; have := j.isLt; omega)
    rw [hw4_len] at h
    change w5.getD wR false = _
    rw [h]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, R_rem, List.mem_map, R_fin, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, hv⟩
      rw [hw4_in (n + j.val) (by have := j.isLt; omega), oneEach_getD_right a b j.isLt] at hv
      have hbe : b = j := Fin.ext (of_decide_eq_true hv)
      rwa [hbe]
    · intro hb
      refine ⟨n + b.val, ⟨b, hb, rfl⟩, ?_⟩
      rw [hw4_in (n + b.val) (by have := b.isLt; omega), oneEach_getD_right a b b.isLt]
      simp
  set newW0 := headGs.foldl stp x0
  have hnewW0_eq : newW0 = finGs.foldl stp w5 := by
    simp only [newW0, headGs, List.foldl_append, w1, w2, w3, w4, w5]
  have hnewW0_len : newW0.length = N + headGs.length := by
    rw [foldl_len, hx0_len]
  have hnewW0_in : ∀ q < N, newW0.getD q false = x0.getD q false := by
    intro q hq; exact foldl_getD_lt _ _ _ (by omega)
  have hnewW0_g0 : newW0.getD N false = (decide (a = u) || decide (b = v)) := by
    rw [hnewW0_eq, foldl_getD_lt _ _ _ (by omega), foldl_getD_lt _ _ _ (by omega),
        foldl_getD_lt _ _ _ (by omega), foldl_getD_lt _ _ _ (by omega),
        foldl_getD_lt _ _ _ (by omega), hw1_g0]
  have hnewW0_mix : ∀ h : Fin k, N + 1 + h.val < newW0.length ∧
      newW0.getD (N + 1 + h.val) false = (decide (a = x h) || decide (b = y h)) := by
    intro h
    have hlt2 : N + 1 + h.val < w2.length := by rw [hw2_len]; have := h.isLt; omega
    refine ⟨by omega, ?_⟩
    rw [hnewW0_eq, foldl_getD_lt _ _ _ (by omega), foldl_getD_lt _ _ _ (by omega),
        foldl_getD_lt _ _ _ (by omega), foldl_getD_lt _ _ _ hlt2, hw2_mix h]
  have hnewW0_sub : newW0.getD wSub false =
      (decide (∃ h : Fin k, a = x h ∨ b = y h) || (decide (a ∉ xs) && decide (b ∉ ys))) := by
    rw [hnewW0_eq]
    simp only [finGs, List.foldl_cons, List.foldl_nil]
    set wA := stp w5 ⟨GateOp.and, [wL, wR]⟩
    have hwAlen : wA.length = wSub := by simp [wA, stp, hw5_len, wSub]
    have hwA_val : wA.getD wAnd false = (decide (a ∉ xs) && decide (b ∉ ys)) := by
      rw [show wAnd = w5.length by omega, getD_stp_eq]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        id_eq, Bool.and_true]
      rw [foldl_getD_lt _ _ _ (by omega), hw4_L, hw5_R]
    rw [← hwAlen, getD_stp_eq]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
      id_eq, Bool.or_false]
    rw [getD_stp_lt w5 _ (by omega), foldl_getD_lt _ _ _ (by omega),
        foldl_getD_lt _ _ _ (by omega), hw3_Q, hwA_val]
  have hC_eval_eq : C.eval x0 = (rest.foldl stp oldW0).getD C.output false := by
    rw [eval_eq, hC_eq]
    simp [oldW0, g0, N]
  have hres_eval_eq : (⟨res.2, res.1.getD C.output 0⟩ : Circuit).eval x0 =
      ((res.2.drop headGs.length).foldl stp newW0).getD (res.1.getD C.output 0) false := by
    rw [eval_eq]
    dsimp only
    obtain ⟨r, hr⟩ := trans_foldl_isInit x y rest (env0, headGs)
    have hres_app : res.2 = headGs ++ r := hr.symm
    have hdrop : res.2.drop headGs.length = r := by rw [hres_app]; simp
    rw [hdrop, hres_app, List.foldl_append]
  have hres1_len : res.1.length = N + C.gates.length := by
    have hlen_only : ∀ (gs : List Gate) (st : List ℕ × List Gate),
        (gs.foldl (transStep x y) st).1.length = st.1.length + gs.length := by
      intro gs; induction gs with
      | nil => intro st; simp
      | cons g gs ih =>
        intro st; simp only [List.foldl_cons, ih, transStep_len, List.length_cons]; omega
    have h1 : res.1.length = env0.length + rest.length := hlen_only rest (env0, headGs)
    omega
  have hCout_res : C.output < res.1.length := by omega
  have henv0_bound' : ∀ i < (env0, headGs).1.length, (env0, headGs).1.getD i 0 < newW0.length := by
    intro i hi; rw [hnewW0_len]; exact henv0_bound i hi
  by_cases hcross : (a = u ∧ ∃ h : Fin k, b = y h) ∨ (b = v ∧ ∃ h : Fin k, a = x h)
  · have hA_true : A a b = true := by
      rcases hcross with ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩
      · exact (hmix h).2.2.2.1
      · exact (hmix h).2.2.1
    have hle_init : ∀ i < env0.length, oldW0.getD i false = true →
        newW0.getD (env0.getD i 0) false = true := by
      intro i hi htrue
      by_cases h1 : i < N
      · rw [henv0_lt i (by omega), hnewW0_in i h1]
        rwa [holdW0_in i h1] at htrue
      · by_cases h2 : i = N
        · subst h2
          rw [henv0_lt N (by omega), hnewW0_g0]
          rwa [holdW0_g0] at htrue
        · have h3 : i = N + 1 := by omega
          subst h3
          rw [henv0_sub, hnewW0_sub]
          rw [holdW0_g1] at htrue
          rcases hcross with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at htrue
    have hmono_run := trans_foldl_rel x y a b (fun o nw => o = true → nw = true)
      (fun a1 b1 a2 b2 h1 h2 h => by
        simp only [Bool.and_eq_true] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩)
      (fun a1 b1 a2 b2 h1 h2 h => by
        simp only [Bool.or_eq_true] at h ⊢; rcases h with ha | hb; exact Or.inl (h1 ha); exact Or.inr (h2 hb))
      (fun _ h => h) rest hpos (env0, headGs) oldW0 newW0
      holdW0_len hnewW0_len (by omega) holdW0_in hnewW0_mix henv0_bound' hrest_read hle_init
    have hold_true : (rest.foldl stp oldW0).getD C.output false = true := by
      rw [← hC_eval_eq, hRep a b, hA_true]
    rw [hres_eval_eq, hA_true]
    exact hmono_run.2 C.output hCout_res hold_true
  · have hxs_iff : a ∉ xs ↔ a ≠ u ∧ ∀ h : Fin k, a ≠ x h := by
      simp only [xs, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h he => h2 h he.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h he => h2 h he.symm⟩⟩
    have hys_iff : b ∉ ys ↔ b ≠ v ∧ ∀ h : Fin k, b ≠ y h := by
      simp only [ys, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h he => h2 h he.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h he => h2 h he.symm⟩⟩
    have hsub_eq : newW0.getD wSub false = oldW0.getD (N + 1) false := by
      rw [hnewW0_sub, holdW0_g1, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
        decide_eq_true_eq, decide_eq_false_iff_not, hxs_iff, hys_iff]
      constructor
      · rintro (⟨h, rfl | rfl⟩ | ⟨⟨hau, _⟩, ⟨hbv, _⟩⟩)
        · refine ⟨(hmix h).1, ?_⟩
          intro hbv; exact hcross (Or.inr ⟨hbv, h, rfl⟩)
        · refine ⟨?_, (hmix h).2.1⟩
          intro hau; exact hcross (Or.inl ⟨hau, h, rfl⟩)
        · exact ⟨hau, hbv⟩
      · rintro ⟨hau, hbv⟩
        by_cases hex : ∃ h : Fin k, a = x h ∨ b = y h
        · exact Or.inl hex
        · push Not at hex
          exact Or.inr ⟨⟨hau, fun h => (hex h).1⟩, ⟨hbv, fun h => (hex h).2⟩⟩
    have heq_init : ∀ i < env0.length, oldW0.getD i false = newW0.getD (env0.getD i 0) false := by
      intro i hi
      by_cases h1 : i < N
      · rw [henv0_lt i (Nat.lt_succ_of_lt h1), holdW0_in i h1, hnewW0_in i h1]
      · by_cases h2 : i = N
        · subst h2
          rw [henv0_lt N (Nat.lt_succ_self N), holdW0_g0, hnewW0_g0]
        · have hi2 : i < N + 2 := henv0_len ▸ hi
          have h3 : i = N + 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hi2)
            (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp h1) (Ne.symm h2)))
          subst h3
          rw [henv0_sub, hsub_eq]
    have hnm_le : n + m ≤ oldW0.length := by
      rw [holdW0_len, henv0_len]; exact Nat.le_add_right _ _
    have heq_run := trans_foldl_rel x y a b Eq
      (fun _ _ _ _ h1 h2 => by rw [h1, h2])
      (fun _ _ _ _ h1 h2 => by rw [h1, h2])
      (fun _ => rfl) rest hpos (env0, headGs) oldW0 newW0
      holdW0_len hnewW0_len hnm_le holdW0_in hnewW0_mix henv0_bound' hrest_read heq_init
    rw [hres_eval_eq, ← heq_run.2 C.output hCout_res, ← hC_eval_eq, hRep a b]

end PEqualNP.Outside.L_meta_27806_aux

theorem PEqualNP.Outside.L_meta_27806 :
  ∀ (n m k : Nat) (A : Fin n → Fin m → Bool) (u : Fin n) (v : Fin m)
    (x : Fin k ↪ Fin n) (y : Fin k ↪ Fin m) (C : PEqualNP.CircuitLowerBounds.Circuit),
  1 ≤ k → k+2 ≤ n → k+2 ≤ m →
  PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C →
  PEqualNP.Represents.Represents A C →
  C.gates[0]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [u.val,n+v.val]⟩ →
  C.gates[1]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [n+m]⟩ →
  (∀ g ∈ C.gates.drop 2, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  (∀ h, x h ≠ u ∧ y h ≠ v ∧ A (x h) v = true ∧ A u (y h) = true ∧
    ∃ g ∈ C.gates.drop 2, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs = [(x h).val,n+(y h).val]) →
  PEqualNP.Represents.RepSizeAtMost A (C.size + (n+m-(4+k))) := by
  exact PEqualNP.Outside.L_meta_27806_aux.main_proof
