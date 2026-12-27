import Target
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/- Based on N. Alon, Disjoint directed cycles, JCT B 68 (1996), Section 2.
   We use nonempty disjoint sets with an internal successor at each vertex.
   A layer of such sets costs at most one outgoing arc per vertex.
   The size reduction uses contraction and a greedy packing of predecessor sets.
   For the recursive split we use exponential moments with an explicit dyadic
   degree schedule, reserving enough slack for integer rounding. -/

namespace AlonPacking
open Finset
variable {V : Type}

structure Circuit (V : Type) where
  n : ℕ
  pos : 0 < n
  f : Fin n → V
  inj : Function.Injective f

def Circuit.arcs (c : Circuit V) : Set (V × V) :=
  Set.range fun i => (c.f i, c.f (finRotate c.n i))

def Circuit.follows (c : Circuit V) (A : V → V → Prop) : Prop :=
  ∀ i, A (c.f i) (c.f (finRotate c.n i))

lemma periodic [Fintype V] [Nonempty V] (g : V → V) :
    ∃ n : ℕ, 0 < n ∧ ∃ x, g^[n] x = x := by
  obtain ⟨z⟩ := ‹Nonempty V›
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card V + 1) => g^[i.val] z) (by simp)
  have aux : ∀ a b : ℕ, a < b → g^[a] z = g^[b] z →
      ∃ n : ℕ, 0 < n ∧ ∃ x, g^[n] x = x := by
    intro a b h eq
    exact ⟨b-a, by omega, g^[a] z, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, eq]⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux _ _ h he
  · exact aux _ _ h he.symm

lemma orbit [Fintype V] [Nonempty V] (g : V → V) :
    ∃ c : Circuit V, ∀ i, c.f (finRotate c.n i) = g (c.f i) := by
  classical
  have h := periodic g
  obtain ⟨hp, x, hx⟩ := Nat.find_spec h
  generalize hn : Nat.find h = n at hp hx
  cases n with
  | zero => omega
  | succ n =>
    let f := fun i : Fin (n+1) => g^[i.val] x
    have aux : ∀ i j : Fin (n+1), i < j → f i ≠ f j := by
      intro i j hij he
      have h1 : g^[j.val - i.val] (g^[i.val] x) = g^[i.val] x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Fin.le_def.mp hij.le)]
        exact he.symm
      have h2 := Nat.find_min' h (m := j.val - i.val) ⟨by omega, _, h1⟩
      omega
    have inj : Function.Injective f := by
      intro i j he
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact aux _ _ hlt he
      · exact aux _ _ hlt he.symm
    refine ⟨⟨n+1, hp, f, inj⟩, ?_⟩
    change ∀ i : Fin (n+1), f (finRotate (n+1) i) = g (f i)
    intro i
    by_cases hil : i = Fin.last n
    · subst i
      rw [finRotate_last]
      change x = g (g^[n] x)
      rw [← Function.iterate_succ_apply' g, hx]
    · unfold f
      rw [coe_finRotate_of_ne_last hil, Function.iterate_succ_apply']

def Rich (A : V → V → Prop) (S : Set V) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∃ y ∈ S, A x y

def Blocks (A : V → V → Prop) (t : ℕ) : Prop :=
  ∃ S : Fin t → Set V, (∀ i, Rich A (S i)) ∧ Pairwise (fun i j => Disjoint (S i) (S j))

lemma inside [Fintype V] {A : V → V → Prop} {S : Set V} (h : Rich A S) :
    ∃ c : Circuit V, c.follows A ∧ ∀ i, c.f i ∈ S := by
  classical
  have : Nonempty S := h.1.to_subtype
  have : ∀ x : S, ∃ y : S, A x y := by
    intro x
    obtain ⟨y, hy, e⟩ := h.2 x x.property
    exact ⟨⟨y,hy⟩,e⟩
  choose g hg using this
  obtain ⟨c, hc⟩ := orbit g
  refine ⟨⟨c.n, c.pos, Subtype.val ∘ c.f, Subtype.val_injective.comp c.inj⟩, ?_, fun i => (c.f i).property⟩
  change ∀ i, A (c.f i) (c.f (finRotate c.n i))
  intro i
  rw [hc]
  exact hg _

def Family (A : V → V → Prop) {I : Type} (c : I → Circuit V) : Prop :=
  (∀ i, (c i).follows A) ∧ Pairwise (fun i j => Disjoint (c i).arcs (c j).arcs)

lemma exportFamily {A : V → V → Prop} {I : Type} {n : ℕ} (e : Fin n ≃ I)
    {c : I → Circuit V} (h : Family A c) : PacksDirectedCycles A n := by
  exact ⟨fun i => (c (e i)).n, fun i => (c (e i)).f,
    fun i => ⟨(c (e i)).pos, (c (e i)).inj, h.1 _⟩,
    fun _ _ hne => h.2 (e.injective.ne hne)⟩

lemma join {A B : V → V → Prop} {t r : ℕ} {c : Fin t → Circuit V}
    (hc : Family A c) (sub : ∀ x y, B x y → A x y)
    (sep : ∀ x y, B x y → ∀ i, (x,y) ∉ (c i).arcs)
    (h : PacksDirectedCycles B r) : PacksDirectedCycles A (t+r) := by
  obtain ⟨m, f, hf, hd⟩ := h
  let d : Fin r → Circuit V := fun i => ⟨m i, (hf i).1, f i, (hf i).2.1⟩
  have dis : ∀ i j, Disjoint (c i).arcs (d j).arcs := by
    intro i j
    apply Set.disjoint_left.mpr
    rintro _ h1 ⟨a, rfl⟩
    exact sep _ _ ((hf j).2.2 a) i h1
  apply exportFamily (c := Sum.elim c d) finSumFinEquiv.symm
  constructor
  · rintro (i|i)
    · exact hc.1 i
    · exact fun a => sub _ _ ((hf i).2.2 a)
  · rintro (i|i) (j|j) hne
    · exact hc.2 (fun e => hne (congrArg Sum.inl e))
    · exact dis i j
    · exact (dis j i).symm
    · exact hd i j (fun e => hne (congrArg Sum.inr e))

def Degree (A : V → V → Prop) (k : ℕ) : Prop :=
  ∀ v, k ≤ {y | A v y}.ncard

lemma strip [Fintype V] {A : V → V → Prop} {t k : ℕ}
    (deg : Degree A (k+1)) (h : Blocks A t) :
    ∃ B : V → V → Prop, Degree B k ∧
      ∀ r, PacksDirectedCycles B r → PacksDirectedCycles A (t+r) := by
  classical
  obtain ⟨S, hS, hd⟩ := h
  choose c hc hs using fun i => inside (hS i)
  have src : ∀ i x y, (x,y) ∈ (c i).arcs → x ∈ S i := by
    rintro i x y ⟨a, ha⟩
    rw [← (Prod.mk.inj ha).1]
    exact hs i a
  have fam : Family A c := by
    refine ⟨hc, ?_⟩
    intro i j hne
    apply Set.disjoint_left.mpr
    rintro ⟨x,y⟩ h1 h2
    exact Set.disjoint_left.mp (hd hne) (src _ _ _ h1) (src _ _ _ h2)
  let B := fun x y => A x y ∧ ∀ i, (x,y) ∉ (c i).arcs
  refine ⟨B, ?_, fun _ => join fam (fun _ _ hxy => hxy.1) (fun _ _ hxy => hxy.2)⟩
  intro x
  let T : Set V := {y | A x y}
  let U : Set V := {y | B x y}
  have gone : ∀ y ∈ T \ U, ∃ i, (x,y) ∈ (c i).arcs := by
    intro y hy
    by_contra! hno
    exact hy.2 ⟨hy.1,hno⟩
  have few : (T \ U).ncard ≤ 1 := by
    apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
    intro y z hy hz
    obtain ⟨i,hi⟩ := gone y hy
    obtain ⟨j,hj⟩ := gone z hz
    have he : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hd hne) (src _ _ _ hi) (src _ _ _ hj)
    subst j
    obtain ⟨a, ha⟩ := hi
    obtain ⟨b, hb⟩ := hj
    have hab := (c i).inj ((Prod.mk.inj ha).1.trans (Prod.mk.inj hb).1.symm)
    subst b
    exact (Prod.mk.inj ha).2.symm.trans (Prod.mk.inj hb).2
  have sub : U ⊆ T := fun _ hy => hy.1
  rw [Set.ncard_sdiff sub] at few
  have hx : k+1 ≤ T.ncard := deg x
  change k ≤ U.ncard
  omega

lemma oneBlock [Fintype V] [Nonempty V] {A : V → V → Prop} {k : ℕ}
    (deg : Degree A (k+1)) : Blocks A 1 := by
  refine ⟨fun _ => Set.univ, fun _ => ⟨Set.univ_nonempty, ?_⟩,
    fun i j hne => (hne (Subsingleton.elim i j)).elim⟩
  intro x _
  obtain ⟨y, h⟩ := (Set.ncard_pos (Set.toFinite _)).mp (lt_of_lt_of_le (Nat.succ_pos k) (deg x))
  exact ⟨y, Set.mem_univ _, h⟩

lemma empty (A : V → V → Prop) : PacksDirectedCycles A 0 :=
  ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

lemma degreeOfFilter [Fintype V] {A : V → V → Prop} [DecidableRel A] {k : ℕ}
    (deg : ∀ v, k ≤ (Finset.univ.filter (A v)).card) : Degree A k := by
  intro v
  have e : {y | A v y} = ↑(Finset.univ.filter (A v)) := by ext; simp
  rw [e, Set.ncard_coe_finset]
  exact deg v

def LayerBound : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (k : ℕ),
    Degree A (k+1) → ∃ t, k+1 ≤ 64*t ∧ Blocks A t

theorem quadratic (layers : LayerBound) [Fintype V] [Nonempty V]
    {A : V → V → Prop} {k : ℕ} (deg : Degree A k) :
    ∃ r : ℕ, k * (k+1) ≤ 128 * r ∧ PacksDirectedCycles A r := by
  induction k generalizing A with
  | zero => exact ⟨0, by simp, empty A⟩
  | succ k ih =>
    obtain ⟨t, ht, h⟩ := layers V A k deg
    obtain ⟨B, hb, step⟩ := strip deg h
    obtain ⟨r, hr, pack⟩ := ih hb
    exact ⟨t+r, by nlinarith, step r pack⟩

lemma missCount [Fintype V] (S : Set V) {t : ℕ} (i : Fin (t+1)) :
    let M := {f : V → Fin (t+1) | ∀ x ∈ S, f x ≠ i}
    M.ncard ≤ t ^ S.ncard * (t+1) ^ (Fintype.card V - S.ncard) := by
  classical
  intro M
  let e : M → ((S → {j : Fin (t+1) // j ≠ i}) × (↥(Sᶜ) → Fin (t+1))) :=
    fun f => (fun x => ⟨f.val x, f.property _ x.property⟩, fun x => f.val x)
  have inj : Function.Injective e := by
    intro f g h
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) ⟨x,hx⟩)
    · exact congrFun (congrArg Prod.snd h) ⟨x,hx⟩
  have le := Fintype.card_le_of_injective e inj
  have hc : Fintype.card {j : Fin (t+1) // j ≠ i} = t := by
    rw [Fintype.card_subtype_compl (fun j => j = i)]
    simp
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, hc, Fintype.card_fin] at le
  have co : Fintype.card ↥(Sᶜ) = Fintype.card V - Fintype.card S :=
    Fintype.card_subtype_compl (fun x => x ∈ S)
  rw [co] at le
  simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using le

lemma basePow (t : ℕ) : 2^64 * t^((t+1)*56) ≤ (t+1)^((t+1)*56) := by
  have h : (0 : ℝ) < t+1 := by positivity
  have hx : (t : ℝ)/(t+1) ≤ Real.exp (-(t+1 : ℝ)⁻¹) := by
    apply le_trans _ (Real.add_one_le_exp _)
    field_simp
    linarith
  have aux := pow_le_pow_left₀ (by positivity) hx ((t+1)*56)
  rw [div_pow, ← Real.exp_nat_mul] at aux
  have eq : (((t+1)*56 : ℕ) : ℝ) * -(t+1 : ℝ)⁻¹ = -56 := by
    push_cast
    field_simp
  rw [eq, Real.exp_neg, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
    le_div_iff₀ (Real.exp_pos _), mul_comm] at aux
  have ee : (2 : ℝ)^64 ≤ Real.exp 56 := by
    have h1 : (2 : ℝ) ≤ Real.exp (7/8) := by
      rw [show (7/8 : ℝ) = 7/16 + 7/16 by norm_num, Real.exp_add]
      nlinarith [Real.add_one_le_exp (7/16)]
    convert pow_le_pow_left₀ (by norm_num) h1 64 using 1
    rw [← Real.exp_nat_mul]
    norm_num
  have le := (mul_le_mul_of_nonneg_right ee (show 0 ≤ (t : ℝ)^((t+1)*56) by positivity)).trans aux
  exact_mod_cast le

lemma missBound [Fintype V] (S : Set V) {t : ℕ} (i : Fin (t+1))
    (hs : (t+1)*56 ≤ S.ncard) :
    {f : V → Fin (t+1) | ∀ x ∈ S, f x ≠ i}.ncard * 2^64 ≤ (t+1)^Fintype.card V := by
  classical
  have le : S.ncard ≤ Fintype.card V := by
    simpa [Set.ncard_eq_toFinset_card', Set.toFinset_card] using Fintype.card_subtype_le (fun x => x ∈ S)
  have aux : 2^64 * t^((t+1)*56) ≤ (t+1)^((t+1)*56) := by
    exact basePow t
  have main : 2^64 * t^S.ncard ≤ (t+1)^S.ncard := by
    have eq := Nat.add_sub_of_le hs
    calc
      _ = 2^64 * t^((t+1)*56 + (S.ncard-(t+1)*56)) := by rw [eq]
      _ ≤ (t+1)^((t+1)*56 + (S.ncard-(t+1)*56)) := by
        rw [pow_add, pow_add, ← mul_assoc]
        exact Nat.mul_le_mul aux (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by rw [eq]
  apply le_trans (Nat.mul_le_mul_right _ (missCount S i))
  rw [mul_comm _ (2^64), ← mul_assoc]
  exact (Nat.mul_le_mul_right _ main).trans (by rw [← pow_add, Nat.add_sub_of_le le])

lemma color [Fintype V] {A : V → V → Prop} {t : ℕ}
    (deg : Degree A ((t+1)*56)) (size : Fintype.card V * (t+1) < 2^64) :
    ∃ f : V → Fin (t+1), ∀ x i, ∃ y, A x y ∧ f y = i := by
  classical
  let I := V × Fin (t+1)
  let M (p : I) := {f : V → Fin (t+1) | ∀ y, A p.1 y → f y ≠ p.2}
  let U := univ.biUnion fun p => (M p).toFinset
  have lt : U.card * 2^64 < (univ : Finset (V → Fin (t+1))).card * 2^64 := by
    calc
      _ ≤ (∑ p : I, (M p).toFinset.card) * 2^64 :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ p : I, (M p).toFinset.card * 2^64 := Finset.sum_mul _ _ _
      _ ≤ ∑ _p : I, (t+1)^Fintype.card V := by
        apply Finset.sum_le_sum
        intro p _
        rw [← Set.ncard_eq_toFinset_card']
        exact missBound {y | A p.1 y} p.2 (deg p.1)
      _ = Fintype.card V * (t+1) * (t+1)^Fintype.card V := by simp [I]
      _ < _ := by
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, mul_comm _ (2^64)]
        exact Nat.mul_lt_mul_of_pos_right size (by positivity)
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card (Nat.lt_of_mul_lt_mul_right lt)
  refine ⟨f, ?_⟩
  intro x i
  by_contra! hn
  apply hf
  exact Finset.mem_biUnion.mpr ⟨(x,i), mem_univ _, Set.mem_toFinset.mpr hn⟩

lemma blocksMono {A B : V → V → Prop} {t : ℕ}
    (sub : ∀ x y, A x y → B x y) (h : Blocks A t) : Blocks B t := by
  obtain ⟨S, hs, hd⟩ := h
  refine ⟨S, fun i => ⟨(hs i).1, ?_⟩, hd⟩
  intro x hx
  obtain ⟨y, hy, he⟩ := (hs i).2 x hx
  exact ⟨y, hy, sub x y he⟩

lemma contract [Fintype V] {A : V → V → Prop} {k : ℕ} (deg : Degree A k)
    {u v : V} (ne : u ≠ v) (a : A u v) (no : ¬ ∃ z, A z u ∧ A z v) :
    ∃ B : {x // x ≠ u} → {x // x ≠ u} → Prop, Degree B k ∧
      ∀ t, Blocks B t → Blocks A t := by
  classical
  let W := {x : V // x ≠ u}
  let q : V → W := fun x => if h : x = u then ⟨v, ne.symm⟩ else ⟨x, h⟩
  have eq (x : V) (h : x ≠ u) : (q x).val = x := by simp [q,h]
  have qu : (q u).val = v := by simp [q]
  let B : W → W → Prop := fun x y => ∃ w, A x.val w ∧ q w = y
  refine ⟨B, ?_, ?_⟩
  · intro x
    have inj : Set.InjOn q {y | A x.val y} := by
      intro y hy z hz he
      have ee := congrArg Subtype.val he
      by_cases hyu : y = u
      · subst y
        by_cases hzu : z = u
        · exact hzu.symm
        rw [qu, eq _ hzu] at ee
        subst z
        exact (no ⟨x.val, hy, hz⟩).elim
      by_cases hzu : z = u
      · subst z
        rw [qu, eq _ hyu] at ee
        subst y
        exact (no ⟨x.val, hz, hy⟩).elim
      rwa [eq _ hyu, eq _ hzu] at ee
    exact (deg x.val).trans (Set.ncard_le_ncard_of_injOn q
      (fun y hy => ⟨y,hy,rfl⟩) inj)
  · rintro t ⟨S, hs, hd⟩
    refine ⟨fun i => q ⁻¹' S i, ?_, fun i j hne =>
      Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (hd hne) hi hj⟩
    intro i
    obtain ⟨x,hx⟩ := (hs i).1
    have fixq : ∀ y : W, q y.val = y := fun y => Subtype.ext (eq _ y.property)
    refine ⟨⟨x.val, show q x.val ∈ S i by rwa [fixq]⟩, ?_⟩
    intro y hy
    by_cases hu : y = u
    · subst y
      have ev : q v = q u := Subtype.ext ((eq _ ne.symm).trans qu.symm)
      exact ⟨v, show q v ∈ S i by rw [ev]; exact hy, a⟩
    obtain ⟨z, hz, w, hw, he⟩ := (hs i).2 (q y) hy
    rw [eq _ hu] at hw
    exact ⟨w, show q w ∈ S i by rwa [he], hw⟩

lemma reverseRich [Fintype V] {A : V → V → Prop} {S : Set V}
    (h : Rich (fun x y => A y x) S) : ∃ T ⊆ S, Rich A T := by
  obtain ⟨c, hc, hs⟩ := inside h
  refine ⟨Set.range c.f, Set.range_subset_iff.mpr hs,
    ⟨c.f ⟨0, c.pos⟩, Set.mem_range_self _⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, rfl⟩ := (finRotate c.n).surjective i
  exact ⟨c.f j, Set.mem_range_self _, hc j⟩

lemma low [Fintype V] (R : V → Finset V) {k : ℕ}
    (hk : ∀ x, (R x).card = k) (U : Finset V) (sz : Fintype.card V < 2 * U.card) :
    ∃ x ∈ U, {z | x ∈ R z}.ncard ≤ 2*k := by
  classical
  by_contra! bad
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hlt : (∑ _x ∈ U, 2*k) < ∑ x ∈ U, (univ.filter fun z => x ∈ R z).card := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro x hx
    have e : {z | x ∈ R z} = ↑(univ.filter fun z => x ∈ R z) := by ext; simp
    simpa only [e, Set.ncard_coe_finset] using bad x hx
  have le : (∑ x ∈ U, (univ.filter fun z => x ∈ R z).card) ≤ ∑ _z : V, k := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro z _
    rw [← Finset.card_filter, ← hk z]
    exact Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2
  have h := hlt.trans_le le
  simp only [sum_const, smul_eq_mul, card_univ] at h
  exact (not_lt.mpr (show Fintype.card V * k ≤ U.card * (2*k) by
    rw [← mul_assoc, mul_comm U.card]; exact Nat.mul_le_mul_right _ sz.le)) h

lemma separated [Fintype V] (R : V → Finset V) {k : ℕ}
    (hk : ∀ x, (R x).card = k) (U : Finset V) (t : ℕ)
    (sz : Fintype.card V + 4*t*k*k ≤ 2 * U.card) (pos : 0 < k) :
    ∃ f : Fin t → V, (∀ i, f i ∈ U) ∧
      Pairwise (fun i j => Disjoint {z | f i ∈ R z} {z | f j ∈ R z}) := by
  classical
  induction t generalizing U with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ t ih =>
    obtain ⟨x, hx, small⟩ := low R hk U (by
      have h : 0 < 4*(t+1)*k*k := by positivity
      omega)
    let P := {z | x ∈ R z}
    let C := P.toFinset.biUnion R
    have hc : C.card ≤ 2*k*k := by
      apply le_trans Finset.card_biUnion_le
      simp_rw [hk]
      rw [sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card']
      exact Nat.mul_le_mul_right k small
    have sz' : Fintype.card V + 4*t*k*k ≤ 2 * (U \ C).card := by
      have := Finset.card_sdiff_add_card_inter U C
      have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := U) (s₂ := C))
      nlinarith
    obtain ⟨f, hf, hd⟩ := ih (U \ C) sz'
    have sep (i : Fin t) : Disjoint {z | x ∈ R z} {z | f i ∈ R z} := by
      apply Set.disjoint_left.mpr
      intro z h1 h2
      exact (mem_sdiff.mp (hf i)).2 (mem_biUnion.mpr ⟨z,Set.mem_toFinset.mpr h1,h2⟩)
    refine ⟨Fin.cons x f, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hx
      | succ i => simpa using (mem_sdiff.mp (hf i)).1
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · simpa using sep _
      · simpa using (sep _).symm
      · simpa using hd (fun e => hij (congrArg Fin.succ e))

lemma large [Fintype V] (R : V → Finset V) {k t : ℕ}
    (hk : ∀ x, (R x).card = k) (pos : 0 < k)
    (dom : ∀ x y, y ∈ R x → ∃ z, x ∈ R z ∧ y ∈ R z)
    (size : 4*t*k*k ≤ Fintype.card V) : Blocks (fun x y => y ∈ R x) t := by
  classical
  obtain ⟨f, _, dis⟩ := separated R hk univ t (by rw [card_univ]; omega) pos
  have rich : ∀ i, Rich (fun x y => x ∈ R y) {z | f i ∈ R z} := by
    intro i
    obtain ⟨y, hy⟩ := Finset.card_pos.mp ((hk (f i)).symm ▸ pos : 0 < (R (f i)).card)
    obtain ⟨z, hz, _⟩ := dom _ _ hy
    refine ⟨⟨z, hz⟩, ?_⟩
    intro x hx
    obtain ⟨w, hw, he⟩ := dom x (f i) hx
    exact ⟨w, he, hw⟩
  choose T sub hr using fun i => reverseRich (A := fun x y => y ∈ R x) (rich i)
  exact ⟨T, hr, fun i j h => (dis h).mono (sub i) (sub j)⟩

def Test (k t : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop),
    Fintype.card V < 4*t*k*k → Degree A k → Blocks A t

theorem reduceSize {k t : ℕ} (hk : 0 < k) (test : Test k t)
    (n : ℕ) (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop)
    (sz : Fintype.card V ≤ n) (deg : Degree A k) : Blocks A t := by
  classical
  induction n generalizing V with
  | zero => have := Fintype.card_pos (α := V); omega
  | succ n ih =>
    by_cases size : Fintype.card V < 4*t*k*k
    · exact test V A size deg
    have pick : ∀ x, ∃ T : Finset V, (∀ y ∈ T, A x y) ∧ T.card = k := by
      intro x
      have le := deg x
      rw [Set.ncard_eq_toFinset_card'] at le
      obtain ⟨T, ht, hc⟩ := Finset.exists_subset_card_eq le
      exact ⟨T, fun y hy => Set.mem_toFinset.mp (ht hy), hc⟩
    choose R sub hr using pick
    apply blocksMono (A := fun x y => y ∈ R x) sub
    by_cases dom : ∀ x y, y ∈ R x → ∃ z, x ∈ R z ∧ y ∈ R z
    · exact large R hr hk dom (by omega)
    push Not at dom
    obtain ⟨u,v,a,h⟩ := dom
    have ne : u ≠ v := by
      rintro rfl
      exact h u a a
    have dr : Degree (fun x y => y ∈ R x) k := by
      intro x
      change k ≤ (↑(R x) : Set V).ncard
      rw [Set.ncard_coe_finset, hr]
    obtain ⟨B, hb, liftB⟩ := contract dr ne a (by
      rintro ⟨z,hz,he⟩
      exact h z hz he)
    have : Nonempty {x // x ≠ u} := ⟨⟨v,ne.symm⟩⟩
    have lt : Fintype.card {x // x ≠ u} < Fintype.card V :=
      Fintype.card_subtype_lt (x := u) (by simp)
    exact liftB t (ih _ B (by omega) hb)

open Real

def bias (S : Finset V) (b : Bool) (f : V → Bool) : ℝ :=
  S.card - 2 * ((S.filter fun x => f x = b).card : ℝ)

lemma moment [Fintype V] [DecidableEq V] (S : Finset V) (b : Bool) (s : ℝ) :
    (∑ f : V → Bool, exp (s * bias S b f)) ≤
      2 ^ Fintype.card V * exp (S.card * (s^2/2)) := by
  classical
  let w (x : V) (a : Bool) : ℝ :=
    if x ∈ S then exp (s - 2*s*(if a = b then 1 else 0)) else 1
  have point (f : V → Bool) : exp (s * bias S b f) = ∏ x, w x (f x) := by
    unfold w
    rw [prod_ite_mem, univ_inter, ← Real.exp_sum, Finset.sum_sub_distrib, sum_const,
      ← Finset.mul_sum, Finset.sum_boole, nsmul_eq_mul]
    unfold bias
    ring_nf
  have term (x : V) : (∑ a : Bool, w x a) ≤
      2 * (if x ∈ S then exp (s^2/2) else 1) := by
    have h := Real.cosh_le_exp_half_sq s
    rw [Real.cosh_eq] at h
    by_cases hx : x ∈ S
    · cases b <;> simp [w, hx, show s - 2*s = -s by ring] <;> linarith
    · simp [w, hx]
  simp_rw [point]
  rw [← Fintype.prod_sum w]
  apply le_trans (Finset.prod_le_prod₀ (fun x _ => by
    apply Finset.sum_nonneg
    intro a _
    unfold w
    split <;> positivity) (fun x _ => term x))
  rw [prod_mul_distrib, prod_const, card_univ, prod_ite_mem, univ_inter, prod_const,
    Real.exp_nat_mul]

lemma splitCount [Fintype V] (R : V → Finset V) {k m : ℕ}
    (hk : ∀ x, (R x).card = k) {s : ℝ} (hs : 0 < s)
    (bound : 2 * (Fintype.card V : ℝ) <
      exp (s * (k - 2 * (m : ℝ)) - k * (s^2/2))) :
    ∃ f : V → Bool, ∀ x b, m ≤ ((R x).filter fun y => f y = b).card := by
  classical
  let I := V × Bool
  let w (p : I) (f : V → Bool) := exp (s * bias (R p.1) p.2 f)
  let N := Fintype.card V
  by_contra! bad
  have term (f : V → Bool) : exp (s * (k - 2 * (m : ℝ))) ≤ ∑ p : I, w p f := by
    obtain ⟨x,b,h⟩ := bad f
    apply le_trans _ (Finset.single_le_sum (f := fun p => w p f)
      (fun _ _ => (Real.exp_pos _).le) (mem_univ (x,b)))
    simp only [w, bias, hk, Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ hs.le
    have h' : (((R x).filter fun y => f y = b).card : ℝ) < m := by exact_mod_cast h
    linarith
  have cmp : (∑ _f : V → Bool, exp (s * (k - 2 * (m : ℝ)))) ≤
      ∑ _p : I, (2:ℝ)^N * exp (k * (s^2/2)) := by
    apply le_trans (Finset.sum_le_sum fun f _ => term f)
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro p _
    simpa only [w, hk] using moment (R p.1) p.2 s
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_bool,
    I, Fintype.card_prod, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, N] at cmp
  rw [Real.exp_sub, lt_div_iff₀ (Real.exp_pos _)] at bound
  have h := mul_lt_mul_of_pos_left bound (show 0 < (2:ℝ)^Fintype.card V by positivity)
  exact (not_lt.mpr cmp) (by convert h using 1; ring)

lemma combine [Fintype V] {A : V → V → Prop} {t m : ℕ} (hm : 0 < m)
    (f : V → Bool) (deg : ∀ x b, m ≤ {y | A x y ∧ f y = b}.ncard)
    (ih : ∀ (W : Type) [Fintype W] [Nonempty W] (B : W → W → Prop),
      Degree B m → Blocks B t) [Nonempty V] : Blocks A (t+t) := by
  classical
  have part (b : Bool) : ∃ S : Fin t → Set V, (∀ i, Rich A (S i)) ∧
      (∀ i, ∀ x ∈ S i, f x = b) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) := by
    let W := {y // f y = b}
    obtain ⟨z⟩ := ‹Nonempty V›
    obtain ⟨y,_,hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp (hm.trans_le (deg z b))
    have : Nonempty W := ⟨⟨y,hy⟩⟩
    let B := fun x y : W => A x.val y.val
    have db : Degree B m := by
      intro x
      have eq : {y | A x.val y ∧ f y = b} = Subtype.val '' {y | B x y} := by
        ext y
        exact ⟨fun h => ⟨⟨y,h.2⟩, h.1, rfl⟩, by rintro ⟨w, hw,rfl⟩; exact ⟨hw,w.property⟩⟩
      have d := deg x.val b
      rwa [eq, Set.ncard_image_of_injective _ Subtype.val_injective] at d
    obtain ⟨T, ht, hd⟩ := ih W B db
    refine ⟨fun i => Subtype.val '' T i, ?_, ?_, ?_⟩
    · intro i
      refine ⟨(ht i).1.image _, ?_⟩
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨w, hw, he⟩ := (ht i).2 x hx
      exact ⟨w.val, ⟨w,hw,rfl⟩, he⟩
    · rintro _ _ ⟨w,_,rfl⟩
      exact w.property
    · intro i j hne
      exact Set.disjoint_image_of_injective Subtype.val_injective (hd hne)
  obtain ⟨S,hs,cs,ds⟩ := part false
  obtain ⟨T,ht,ct,dt⟩ := part true
  have sep (i j) : Disjoint (S i) (T j) := Set.disjoint_left.mpr fun x hx hy =>
    Bool.false_ne_true ((cs i x hx).symm.trans (ct j x hy))
  let U := Sum.elim S T
  have hd : Pairwise fun i j => Disjoint (U i) (U j) := by
    rintro (i|i) (j|j) hne
    · exact ds (fun e => hne (congrArg Sum.inl e))
    · exact sep i j
    · exact (sep j i).symm
    · exact dt (fun e => hne (congrArg Sum.inr e))
  let e : Fin (t+t) ≃ Fin t ⊕ Fin t := finSumFinEquiv.symm
  refine ⟨fun i => U (e i), ?_, fun _ _ h => hd (e.injective.ne h)⟩
  intro i
  change Rich A (U (e i))
  rcases e i with j|j
  · exact hs j
  · exact ht j

noncomputable def rate (m : ℕ) : ℝ := (3/4 : ℝ)^m
noncomputable def cost (m t : ℕ) : ℕ := ⌈(64 - 8*rate m) * t⌉₊

lemma ratePos (m : ℕ) : 0 < rate m := by unfold rate; positivity
lemma rateLe (m : ℕ) : rate m ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

lemma costBounds (m t : ℕ) :
    (64 - 8*rate m) * t ≤ (cost m t : ℝ) ∧
    (cost m t : ℝ) < (64 - 8*rate m) * t + 1 ∧ cost m t ≤ 64*t := by
  have h := ratePos m
  have le := rateLe m
  refine ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg (by linarith) (by positivity)), ?_⟩
  apply Nat.ceil_le.mpr
  push_cast
  nlinarith [mul_nonneg h.le (Nat.cast_nonneg (α := ℝ) t)]

lemma costPos {t : ℕ} (ht : 0 < t) (m : ℕ) : 0 < cost m t := by
  have h := (costBounds m t).1
  have h1 : 0 < (64 - 8*rate m) * t := mul_pos (by linarith [rateLe m]) (by positivity)
  exact_mod_cast h1.trans_le h

lemma rateGrowth (m : ℕ) :
    1 + (m : ℝ)/8 ≤ rate m ^ 2 * 2^m := by
  unfold rate
  rw [← pow_mul, Nat.mul_comm m, pow_mul, ← mul_pow]
  convert one_add_mul_le_pow (a := (1/8:ℝ)) (by norm_num) m using 1
  · ring
  · norm_num

lemma margin {m t : ℕ} (lo : 4096*2^m < t) :
    4096 * (1 + (m : ℝ)/8) ≤ rate m ^ 2 * t := by
  have hl : 4096*(2:ℝ)^m < t := by exact_mod_cast lo
  nlinarith [rateGrowth m, mul_le_mul_of_nonneg_left hl.le (sq_nonneg (rate m))]

lemma gap {m t : ℕ} (lo : 4096*2^m < t) :
    (7/4 : ℝ) * rate m * t ≤ (cost (m+1) t : ℝ) - 2 * cost m ((t+1)/2) := by
  have h := (costBounds (m+1) t).1
  have he : rate (m+1) = rate m * (3/4) := pow_succ _ _
  rw [he] at h
  have ht : 2 * (((t+1)/2 : ℕ) : ℝ) ≤ (t : ℝ)+1 := by
    exact_mod_cast (show 2*((t+1)/2) ≤ t+1 by omega)
  have h1 : 4096 ≤ rate m * t := by
    have aux : rate m ^ 2 ≤ rate m := by nlinarith [ratePos m, rateLe m]
    linarith [Nat.cast_nonneg (α := ℝ) m, margin lo, mul_le_mul_of_nonneg_right aux (Nat.cast_nonneg (α := ℝ) t)]
  have h2 := mul_le_mul_of_nonneg_left ht (show 0 ≤ 64 - 8*rate m by linarith [rateLe m])
  linarith [(costBounds m ((t+1)/2)).2.1, ratePos m]

lemma growth {m t : ℕ} (lo : 4096*2^m < t) :
    (90 : ℝ) + 8*m ≤
      rate m / 32 * ((cost (m+1) t : ℝ) - 2 * cost m ((t+1)/2)) -
        cost (m+1) t * ((rate m / 32)^2/2) := by
  have le : (cost (m+1) t : ℝ) ≤ 64*t := by exact_mod_cast (costBounds (m+1) t).2.2
  have h := mul_le_mul_of_nonneg_left (gap lo) (ratePos m).le
  have h' := mul_le_mul_of_nonneg_right le (sq_nonneg (rate m))
  linarith [Nat.cast_nonneg (α := ℝ) m, margin lo]

lemma splitBound {m t n : ℕ} (lo : 4096*2^m < t) (hi : t ≤ 4096*2^(m+1))
    (sz : n < 4*t*cost (m+1) t*cost (m+1) t) :
    2 * (n : ℝ) < exp (rate m / 32 * ((cost (m+1) t : ℝ) - 2 * cost m ((t+1)/2)) -
        cost (m+1) t * ((rate m / 32)^2/2)) := by
  have ht : t ≤ 8192*2^m := by rw [pow_succ] at hi; omega
  have hk : cost (m+1) t ≤ 524288*2^m :=
    (costBounds (m+1) t).2.2.trans (by omega)
  have hn : 2*n < 2^(54+3*m) := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left sz (by decide : 0 < 2))
    apply le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 4 ht) hk) hk))
    rw [pow_add, mul_comm 3 m, pow_mul]
    ring_nf
    exact le_rfl
  have hn' : 2 * (n : ℝ) < 2^(54+3*m) := by exact_mod_cast hn
  apply hn'.trans_le
  have he : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  apply le_trans (pow_le_pow_left₀ (by norm_num) he _)
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  linarith [growth lo, Nat.cast_nonneg (α := ℝ) m]

lemma takeBlocks {A : V → V → Prop} {t u : ℕ} (h : Blocks A t) (le : u ≤ t) :
    Blocks A u := by
  obtain ⟨S, hs, hd⟩ := h
  exact ⟨fun i => S (Fin.castLE le i), fun i => hs _,
    fun _ _ hne => hd ((Fin.castLE_injective le).ne hne)⟩

lemma splitStep {m t : ℕ} (lo : 4096*2^m < t) (hi : t ≤ 4096*2^(m+1))
    (ih : ∀ (W : Type) [Fintype W] [Nonempty W] (B : W → W → Prop),
      Degree B (cost m ((t+1)/2)) → Blocks B ((t+1)/2)) :
    Test (cost (m+1) t) t := by
  classical
  intro W _ _ A size deg
  have pick : ∀ x, ∃ T : Finset W, (∀ y ∈ T, A x y) ∧ T.card = cost (m+1) t := by
    intro x
    have le := deg x
    rw [Set.ncard_eq_toFinset_card'] at le
    obtain ⟨T, ht, hc⟩ := Finset.exists_subset_card_eq le
    exact ⟨T, fun y hy => Set.mem_toFinset.mp (ht hy), hc⟩
  choose R sub hr using pick
  obtain ⟨f, hf⟩ := splitCount R hr (s := rate m / 32)
    (div_pos (ratePos m) (by norm_num)) (splitBound lo hi size)
  have d : ∀ x b, cost m ((t+1)/2) ≤ {y | A x y ∧ f y = b}.ncard := by
    intro x b
    apply le_trans (hf x b)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact ⟨sub x y hy, he⟩
  exact takeBlocks (combine (costPos (by omega) m) f d ih) (by omega)

lemma startStep {t : ℕ} (ht : 0 < t) (hi : t ≤ 4096) : Test (cost 0 t) t := by
  intro W _ _ A size deg
  have hk : cost 0 t = 56*t := by
    unfold cost rate
    norm_num
    exact_mod_cast (Nat.ceil_natCast (R := ℝ) (56*t))
  rw [hk] at size deg
  cases t with
  | zero => omega
  | succ t =>
    have sz : Fintype.card W * (t+1) < 2^64 := by
      apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right size ht)
      have le := Nat.mul_le_mul_left 56 hi
      exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hi) le)
        le) hi).trans (by norm_num)
    rw [mul_comm] at deg
    obtain ⟨f, hf⟩ := color deg sz
    obtain ⟨z⟩ := ‹Nonempty W›
    refine ⟨fun i => {x | f x = i}, ?_, ?_⟩
    · intro i
      obtain ⟨y, _, hy⟩ := hf z i
      refine ⟨⟨y, hy⟩, ?_⟩
      intro x _
      obtain ⟨w, hw, he⟩ := hf x i
      exact ⟨w, he, hw⟩
    · intro i j hne
      exact Set.disjoint_left.mpr fun x (hi : f x = i) (hj : f x = j) => hne (hi.symm.trans hj)

theorem layersAt (m t : ℕ) (ht : 0 < t) (hi : t ≤ 4096*2^m)
    (W : Type) [Fintype W] [Nonempty W] (B : W → W → Prop)
    (deg : Degree B (cost m t)) : Blocks B t := by
  induction m generalizing t W with
  | zero =>
    exact reduceSize (costPos ht 0) (startStep ht (by simpa using hi)) _ W B le_rfl deg
  | succ m ih =>
    by_cases lo : 4096*2^m < t
    · have hu : (t+1)/2 ≤ 4096*2^m := by rw [pow_succ] at hi; omega
      exact reduceSize (costPos ht (m+1)) (splitStep lo hi (ih _ (by omega) hu)) _ W B le_rfl deg
    have mono : cost m t ≤ cost (m+1) t := by
      apply Nat.ceil_mono
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [show rate (m+1) = rate m * (3/4) from pow_succ _ _]
      linarith [ratePos m]
    exact ih t ht (by omega) W B fun x => mono.trans (deg x)
lemma doublePow {t : ℕ} (ht : 0 < t) : 2 * t^t ≤ (t+1)^t := by
  have h : (0 : ℚ) < t := by exact_mod_cast ht
  have aux := one_add_mul_le_pow (a := 1 / (t : ℚ)) (by linarith [show (0 : ℚ) ≤ 1/t by positivity]) t
  rw [mul_one_div, div_self h.ne', add_div' _ _ _ h.ne'] at aux
  rw [div_pow, le_div_iff₀ (by positivity)] at aux
  norm_num at aux
  exact_mod_cast aux

lemma tinyMissBound [Fintype V] (S : Set V) {t : ℕ} (i : Fin (t+1))
    (ht : 0 < t) (hs : t * 64 ≤ S.ncard) :
    {f : V → Fin (t+1) | ∀ x ∈ S, f x ≠ i}.ncard * 2^64 ≤ (t+1)^Fintype.card V := by
  classical
  have le : S.ncard ≤ Fintype.card V := by
    simpa [Set.ncard_eq_toFinset_card', Set.toFinset_card] using Fintype.card_subtype_le (fun x => x ∈ S)
  have aux : 2^64 * t^(t*64) ≤ (t+1)^(t*64) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (doublePow ht) _
  have main : 2^64 * t^S.ncard ≤ (t+1)^S.ncard := by
    have eq := Nat.add_sub_of_le hs
    calc
      _ = 2^64 * t^(t*64 + (S.ncard-t*64)) := by rw [eq]
      _ ≤ (t+1)^(t*64 + (S.ncard-t*64)) := by
        rw [pow_add, pow_add, ← mul_assoc]
        exact Nat.mul_le_mul aux (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by rw [eq]
  apply le_trans (Nat.mul_le_mul_right _ (missCount S i))
  rw [mul_comm _ (2^64), ← mul_assoc]
  exact (Nat.mul_le_mul_right _ main).trans (by rw [← pow_add, Nat.add_sub_of_le le])

lemma tinyColor [Fintype V] {A : V → V → Prop} {t : ℕ} (ht : 0 < t)
    (deg : Degree A (t*64)) (size : Fintype.card V * (t+1) < 2^64) :
    ∃ f : V → Fin (t+1), ∀ x i, ∃ y, A x y ∧ f y = i := by
  classical
  let I := V × Fin (t+1)
  let M (p : I) := {f : V → Fin (t+1) | ∀ y, A p.1 y → f y ≠ p.2}
  let U := univ.biUnion fun p => (M p).toFinset
  have lt : U.card * 2^64 < (univ : Finset (V → Fin (t+1))).card * 2^64 := by
    calc
      _ ≤ (∑ p : I, (M p).toFinset.card) * 2^64 :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ p : I, (M p).toFinset.card * 2^64 := Finset.sum_mul _ _ _
      _ ≤ ∑ _p : I, (t+1)^Fintype.card V := by
        apply Finset.sum_le_sum
        intro p _
        rw [← Set.ncard_eq_toFinset_card']
        exact tinyMissBound {y | A p.1 y} p.2 ht (deg p.1)
      _ = Fintype.card V * (t+1) * (t+1)^Fintype.card V := by simp [I]
      _ < _ := by
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, mul_comm _ (2^64)]
        exact Nat.mul_lt_mul_of_pos_right size (by positivity)
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card (Nat.lt_of_mul_lt_mul_right lt)
  refine ⟨f, ?_⟩
  intro x i
  by_contra! hn
  apply hf
  exact Finset.mem_biUnion.mpr ⟨(x,i), mem_univ _, Set.mem_toFinset.mpr hn⟩

lemma boundedLayer [Fintype V] [Nonempty V] {A : V → V → Prop} {k : ℕ}
    (deg : Degree A (k+1)) (size : Fintype.card V * (k/64+1) < 2^64) :
    Blocks A (k/64+1) := by
  by_cases ht : k/64 = 0
  · rw [ht]
    exact oneBlock deg
  have d : Degree A (k/64*64) := fun x => (show k/64*64 ≤ k+1 by omega).trans (deg x)
  obtain ⟨f, hf⟩ := tinyColor (by omega) d size
  obtain ⟨z⟩ := ‹Nonempty V›
  refine ⟨fun i => {x | f x = i}, ?_, ?_⟩
  · intro i
    obtain ⟨y, _, hy⟩ := hf z i
    refine ⟨⟨y, hy⟩, ?_⟩
    intro x _
    obtain ⟨w, hw, he⟩ := hf x i
    exact ⟨w, he, hw⟩
  · intro i j hne
    exact Set.disjoint_left.mpr fun x (hi : f x = i) (hj : f x = j) => hne (hi.symm.trans hj)

lemma enough {t : ℕ} (ht : 8 ≤ t) : ∃ m, t ≤ 4096*2^m ∧ cost m t + 63 ≤ 64*t := by
  have ex : ∃ m : ℕ, t ≤ 4096*2^m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt t (by decide : 1 < (2:ℕ))
    exact ⟨m, by omega⟩
  let m := Nat.find ex
  refine ⟨m, Nat.find_spec ex, ?_⟩
  have h : 8 ≤ rate m * t := by
    have mini : ∀ j < m, ¬ t ≤ 4096*2^j := fun _ hj => Nat.find_min ex hj
    generalize em : m = j at mini ⊢
    cases j with
    | zero => simpa [rate] using (show (8:ℝ) ≤ t by exact_mod_cast ht)
    | succ i =>
      have lo : 4096*2^i < t := lt_of_not_ge (mini i (by omega))
      have aux : rate i ^ 2 ≤ rate i := by nlinarith [ratePos i, rateLe i]
      rw [show rate (i+1) = rate i * (3/4) from pow_succ _ _]
      linarith [margin lo, Nat.cast_nonneg (α := ℝ) i,
        mul_le_mul_of_nonneg_right aux (Nat.cast_nonneg (α := ℝ) t)]
  have le : (cost m t : ℝ) + 63 ≤ 64*t := by linarith [(costBounds m t).2.1]
  exact_mod_cast le

theorem allLayers : LayerBound := by
  intro W _ _ B k deg
  refine ⟨k/64+1, by omega, ?_⟩
  by_cases ht : 8 ≤ k/64+1
  · obtain ⟨m,hi,le⟩ := enough ht
    exact layersAt m _ (by omega) hi W B fun x => le_trans (by omega) (deg x)
  apply reduceSize (Nat.succ_pos k) _ (Fintype.card W) W B le_rfl deg
  intro V _ _ A sz d
  apply boundedLayer d
  have ha : k/64+1 ≤ 7 := by omega
  have hb : k+1 ≤ 448 := by omega
  exact (Nat.mul_lt_mul_of_pos_right sz (Nat.succ_pos _)).trans_le
    ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 ha) hb)
      hb) ha).trans (by norm_num))

end AlonPacking
