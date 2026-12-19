import Target


lemma reverse_of_mem_exteriorPower_two
    {V : Type} [AddCommGroup V] [Module ℝ V] (q : QuadraticForm ℝ V)
    {b : CliffordAlgebra q}
    (hb : CliffordAlgebra.equivExterior q b ∈ ExteriorAlgebra.exteriorPower ℝ 2 V) :
    CliffordAlgebra.reverse b = -b := by
  have hmain : ∀ y ∈ ExteriorAlgebra.exteriorPower ℝ 2 V,
      CliffordAlgebra.reverse ((CliffordAlgebra.equivExterior q).symm y) =
        -((CliffordAlgebra.equivExterior q).symm y) := by
    intro y hy
    change y ∈ LinearMap.range (ExteriorAlgebra.ι ℝ : V →ₗ[ℝ] ExteriorAlgebra ℝ V) ^ 2 at hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro x₁ hx₁ x₂ hx₂
      rcases hx₁ with ⟨u, rfl⟩
      rcases hx₂ with ⟨v, rfl⟩
      have hsymm : (CliffordAlgebra.equivExterior q).symm
          (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v) =
          CliffordAlgebra.ι q u * CliffordAlgebra.ι q v -
            algebraMap ℝ (CliffordAlgebra q) (QuadraticMap.associated (R := ℝ) q u v) := by
        simp only [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_symm,
          CliffordAlgebra.changeFormEquiv_apply, ExteriorAlgebra.ι]
        rw [CliffordAlgebra.changeForm_ι_mul_ι]
        have hneg : (-QuadraticMap.associated (R := ℝ) (-q)) u v =
            QuadraticMap.associated (R := ℝ) q u v := by
          simp [QuadraticMap.associated_apply]
        rw [hneg]
      rw [hsymm, map_sub, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι,
        CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse.commutes]
      have hswap := CliffordAlgebra.ι_mul_ι_add_swap (Q := q) u v
      have hpolar : QuadraticMap.polar q u v = 2 * QuadraticMap.associated (R := ℝ) q u v := by
        simp only [QuadraticMap.associated_apply, QuadraticMap.polar]
        change q (u + v) - q u - q v = (2 : ℝ) * (⅟(2 : ℝ) * (q (u + v) - q u - q v))
        rw [← mul_assoc, mul_invOf_self, one_mul]
      rw [hpolar, map_mul, map_ofNat] at hswap
      have hvu : CliffordAlgebra.ι q v * CliffordAlgebra.ι q u =
          2 * algebraMap ℝ (CliffordAlgebra q) (QuadraticMap.associated (R := ℝ) q u v) -
            CliffordAlgebra.ι q u * CliffordAlgebra.ι q v := eq_sub_of_add_eq' hswap
      rw [hvu, two_mul]
      abel
    · intro x y hx hy
      rw [map_add, map_add, hx, hy, neg_add]
  have h1 := hmain _ hb
  rw [LinearEquiv.symm_apply_apply] at h1
  exact h1

lemma prod_rotor_mul_B
    {A : Type*} [Ring A] [Algebra ℝ A] {k : ℕ}
    (B : Fin k → A) (c s : Fin k → ℝ)
    (hanti : ∀ i j, i ≠ j → B i * B j = -(B j * B i))
    (a : Fin k) (l : List (Fin k)) (ha : a ∉ l) :
    (l.map (fun i => algebraMap ℝ A (c i) + s i • B i)).prod * B a =
      B a * (l.map (fun i => algebraMap ℝ A (c i) - s i • B i)).prod ∧
    (l.map (fun i => algebraMap ℝ A (c i) - s i • B i)).prod * B a =
      B a * (l.map (fun i => algebraMap ℝ A (c i) + s i • B i)).prod := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    simp only [List.mem_cons, not_or] at ha
    obtain ⟨ih1, ih2⟩ := ih ha.2
    have hxa : B x * B a = -(B a * B x) := hanti x a (Ne.symm ha.1)
    constructor
    · simp only [List.map_cons, List.prod_cons, mul_assoc, ih1]
      rw [← mul_assoc (algebraMap ℝ A (c x) + s x • B x), add_mul, Algebra.commutes,
        smul_mul_assoc, hxa, smul_neg, ← mul_smul_comm, ← sub_eq_add_neg, ← mul_sub, mul_assoc]
    · simp only [List.map_cons, List.prod_cons, mul_assoc, ih2]
      rw [← mul_assoc (algebraMap ℝ A (c x) - s x • B x), sub_mul, Algebra.commutes,
        smul_mul_assoc, hxa, smul_neg, sub_neg_eq_add, ← mul_smul_comm, ← mul_add, mul_assoc]

lemma sort_insert_of_lt
    {k : ℕ} (a : Fin k) (T : Finset (Fin k)) (hlt : ∀ x ∈ T, a < x) :
    (insert a T).sort (· ≤ ·) = a :: T.sort (· ≤ ·) := by
  have haT : a ∉ T := fun h => lt_irrefl a (hlt a h)
  have h1 : (insert a T).toList.Perm (a :: T.toList) := Finset.toList_insert haT
  have hperm : ((insert a T).sort (· ≤ ·)).Perm (a :: T.sort (· ≤ ·)) :=
    (Finset.sort_perm_toList (insert a T) (· ≤ ·)).trans
      (h1.trans ((Finset.sort_perm_toList T (· ≤ ·)).symm.cons a))
  refine hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    ((insert a T).pairwise_sort (· ≤ ·)) ?_
  rw [List.pairwise_cons]
  refine ⟨fun x hx => le_of_lt (hlt x ((Finset.mem_sort (· ≤ ·)).1 hx)),
    T.pairwise_sort (· ≤ ·)⟩

def stepMat {k : ℕ} (c s : Fin k → ℝ) (S : Finset (Fin k)) (i : Fin k) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun row col =>
    if i ∈ S then
      if row = 0 ∧ col = 0 then c i * s i else -(c i * s i)
    else if row = col then c i ^ 2
    else if row = 0 then s i ^ 2 else -(s i ^ 2)

lemma loop_expansion_aux
    {A : Type*} [Ring A] [Algebra ℝ A] {k : ℕ}
    (B : Fin k → A) (c s : Fin k → ℝ)
    (hsq : ∀ i, B i ^ 2 = -1)
    (hanti : ∀ i j, i ≠ j → B i * B j = -(B j * B i))
    (l : List (Fin k)) (hpw : l.Pairwise (· < ·)) :
    (l.map (fun i => algebraMap ℝ A (c i) + s i • B i)).prod *
      (l.map (fun i => algebraMap ℝ A (c i) - s i • B i)).prod =
      Finset.sum l.toFinset.powerset (fun S =>
        ((l.map (stepMat c s S)).prod 0 0 + (l.map (stepMat c s S)).prod 0 1) •
          ((S.sort (· ≤ ·)).map B).prod) ∧
    (l.map (fun i => algebraMap ℝ A (c i) - s i • B i)).prod *
      (l.map (fun i => algebraMap ℝ A (c i) - s i • B i)).prod =
      Finset.sum l.toFinset.powerset (fun S =>
        ((l.map (stepMat c s S)).prod 1 0 + (l.map (stepMat c s S)).prod 1 1) •
          ((S.sort (· ≤ ·)).map B).prod) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.pairwise_cons] at hpw
    obtain ⟨hlt, hpw_tl⟩ := hpw
    obtain ⟨ih0, ih1⟩ := ih hpw_tl
    have ha_not_tl : a ∉ tl := fun h => lt_irrefl a (hlt a h)
    obtain ⟨hswapL, hswapR⟩ := prod_rotor_mul_B B c s hanti a tl ha_not_tl
    set rotor : Fin k → A := fun i => algebraMap ℝ A (c i) + s i • B i
    set rotorRev : Fin k → A := fun i => algebraMap ℝ A (c i) - s i • B i
    set L := (tl.map rotor).prod
    set R := (tl.map rotorRev).prod
    have hBa2 : B a * B a = -1 := by rw [← pow_two, hsq a]
    have hLR : (rotor a * L) * (rotorRev a * R) =
        (c a ^ 2 • (L * R) + s a ^ 2 • (R * R)) +
          B a * ((c a * s a) • (L * R) - (c a * s a) • (R * R)) := by
      have hmid : L * rotorRev a = c a • L - s a • (B a * R) := by
        simp only [rotorRev, mul_sub, Algebra.mul_smul_comm, ← Algebra.commutes,
          ← Algebra.smul_def, hswapL]
      calc (rotor a * L) * (rotorRev a * R)
          = rotor a * (L * rotorRev a) * R := by simp only [mul_assoc]
        _ = (c a • (1 : A) + s a • B a) * (c a • L - s a • (B a * R)) * R := by
            rw [hmid]; simp only [rotor, Algebra.smul_def, mul_one]
        _ = (c a * c a) • (L * R) - (c a * s a) • (B a * (R * R)) +
            ((s a * c a) • (B a * (L * R)) - (s a * s a) • ((B a * B a) * (R * R))) := by
            simp only [add_mul, mul_sub, sub_mul, smul_add, smul_mul_assoc,
              mul_smul_comm, smul_smul, one_mul, mul_assoc]
            module
        _ = (c a ^ 2 • (L * R) + s a ^ 2 • (R * R)) +
            B a * ((c a * s a) • (L * R) - (c a * s a) • (R * R)) := by
            rw [hBa2, neg_one_mul, smul_neg, mul_sub, mul_smul_comm, mul_smul_comm,
              pow_two, pow_two]
            module
    have hRR : (rotorRev a * R) * (rotorRev a * R) =
        (-(s a ^ 2) • (L * R) + c a ^ 2 • (R * R)) +
          B a * ((-(c a * s a)) • (L * R) + (-(c a * s a)) • (R * R)) := by
      have hmid : R * rotorRev a = c a • R - s a • (B a * L) := by
        simp only [rotorRev, mul_sub, Algebra.mul_smul_comm, ← Algebra.commutes,
          ← Algebra.smul_def, hswapR]
      calc (rotorRev a * R) * (rotorRev a * R)
          = rotorRev a * (R * rotorRev a) * R := by simp only [mul_assoc]
        _ = (c a • (1 : A) - s a • B a) * (c a • R - s a • (B a * L)) * R := by
            rw [hmid]; simp only [rotorRev, Algebra.smul_def, mul_one]
        _ = (c a * c a) • (R * R) - (c a * s a) • (B a * (L * R)) -
            ((s a * c a) • (B a * (R * R)) - (s a * s a) • ((B a * B a) * (L * R))) := by
            simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc,
              mul_smul_comm, smul_smul, one_mul, mul_assoc]
            module
        _ = (-(s a ^ 2) • (L * R) + c a ^ 2 • (R * R)) +
            B a * ((-(c a * s a)) • (L * R) + (-(c a * s a)) • (R * R)) := by
            rw [hBa2, neg_one_mul, smul_neg, mul_add, mul_smul_comm, mul_smul_comm,
              pow_two, pow_two]
            module
    have hpow : (a :: tl).toFinset.powerset =
        tl.toFinset.powerset ∪ tl.toFinset.powerset.image (insert a) := by
      rw [List.toFinset_cons, Finset.powerset_insert]
    have hdisj : Disjoint tl.toFinset.powerset (tl.toFinset.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_powerset] at hS1
      rcases Finset.mem_image.1 hS2 with ⟨T, _, rfl⟩
      have : a ∈ tl.toFinset := hS1 (Finset.mem_insert_self a T)
      exact ha_not_tl (List.mem_toFinset.1 this)
    have hinj : Set.InjOn (insert a) (tl.toFinset.powerset : Set (Finset (Fin k))) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 : a ∉ T₁ := fun h => ha_not_tl (List.mem_toFinset.1 (Finset.mem_powerset.1 hT₁ h))
      have h2 : a ∉ T₂ := fun h => ha_not_tl (List.mem_toFinset.1 (Finset.mem_powerset.1 hT₂ h))
      have := congrArg (fun X => X.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    have hstep_tl : ∀ T ∈ tl.toFinset.powerset,
        tl.map (stepMat c s (insert a T)) = tl.map (stepMat c s T) := by
      intro T _
      refine List.map_congr_left fun x hx => ?_
      have hxa : x ≠ a := ne_of_gt (hlt x hx)
      ext r j
      simp [stepMat, hxa]
    have hsub_ins : ∀ T ∈ tl.toFinset.powerset,
        (((insert a T).sort (· ≤ ·)).map B).prod = B a * ((T.sort (· ≤ ·)).map B).prod := by
      intro T hT
      have hltT : ∀ x ∈ T, a < x := fun x hx =>
        hlt x (List.mem_toFinset.1 (Finset.mem_powerset.1 hT hx))
      simp only [sort_insert_of_lt a T hltT, List.map_cons, List.prod_cons]
    constructor
    · simp only [List.map_cons, List.prod_cons]
      rw [hLR, ih0, ih1, hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
        Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun T hT => ?_
        have haT : a ∉ T := fun h => ha_not_tl (List.mem_toFinset.1 (Finset.mem_powerset.1 hT h))
        rw [smul_smul, smul_smul, ← add_smul]
        congr 1
        simp [Matrix.mul_apply, Fin.sum_univ_two, stepMat, haT]
        ring
      · refine Finset.sum_congr rfl fun T hT => ?_
        rw [hstep_tl T hT, hsub_ins T hT, smul_smul, smul_smul, ← sub_smul, mul_smul_comm]
        congr 1
        simp [Matrix.mul_apply, Fin.sum_univ_two, stepMat]
        ring
    · simp only [List.map_cons, List.prod_cons]
      rw [hRR, ih0, ih1, hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
        Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun T hT => ?_
        have haT : a ∉ T := fun h => ha_not_tl (List.mem_toFinset.1 (Finset.mem_powerset.1 hT h))
        rw [smul_smul, smul_smul, ← add_smul]
        congr 1
        simp [Matrix.mul_apply, Fin.sum_univ_two, stepMat, haT]
        ring
      · refine Finset.sum_congr rfl fun T hT => ?_
        rw [hstep_tl T hT, hsub_ins T hT, smul_smul, smul_smul, ← add_smul, mul_smul_comm]
        congr 1
        simp [Matrix.mul_apply, Fin.sum_univ_two, stepMat]
        ring

lemma coeff_eq_zero_of_k_three (c s : Fin 3 → ℝ) :
    ((List.finRange 3).map (stepMat c s Finset.univ)).prod 0 0 +
      ((List.finRange 3).map (stepMat c s Finset.univ)).prod 0 1 = 0 := by
  have hfr : List.finRange 3 = [0, 1, 2] := by decide
  rw [hfr]
  simp [Matrix.mul_apply, Fin.sum_univ_two, stepMat]

lemma repr_eq_zero_of_mem_exteriorPower
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (basis : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    {g : ℕ} {x : ExteriorAlgebra ℝ V}
    (hx : x ∈ ExteriorAlgebra.exteriorPower ℝ g V)
    {A : Finset (Fin (Module.finrank ℝ V))} (hA : A.card ≠ g) :
    basis.ExteriorAlgebra.repr x A = 0 := by
  let b_g := basis.exteriorPower g
  have hmem : x = ((⟨x, hx⟩ : ExteriorAlgebra.exteriorPower ℝ g V) : ExteriorAlgebra ℝ V) := rfl
  rw [hmem, ← b_g.sum_repr ⟨x, hx⟩]
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hcoe : (b_g s : ExteriorAlgebra ℝ V) = basis.ExteriorAlgebra s.1 :=
    (ExteriorAlgebra.basis_eq_coe_basis basis s).symm
  rw [hcoe, basis.ExteriorAlgebra.repr_self, Finsupp.single_apply]
  have hne : s.1 ≠ A := fun h => hA (by rw [← h]; exact s.2)
  simp [hne]

lemma contractLeft_prod_of_ortho_list
    {V : Type} [AddCommGroup V] [Module ℝ V] (q : QuadraticForm ℝ V)
    (u : V) (l : List V)
    (hortho : ∀ v ∈ l, QuadraticMap.associated (R := ℝ) q u v = 0) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
      (QuadraticMap.associated (R := ℝ) (-q) u)
      ((l.map (ExteriorAlgebra.ι ℝ)).prod) = 0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hortho
    simp only [List.map_cons, List.prod_cons, ExteriorAlgebra.ι]
    rw [CliffordAlgebra.contractLeft_ι_mul]
    have hzero : QuadraticMap.associated (R := ℝ) (-q) u a = 0 := by
      have ho : QuadraticMap.associated (R := ℝ) q u a = 0 := hortho.1
      simp only [QuadraticMap.associated_apply, neg_apply] at ho ⊢
      rw [show -q (u + a) - -q u - -q a = -(q (u + a) - q u - q a) by ring,
        smul_neg, ho, neg_zero]
    rw [hzero, zero_smul, ih hortho.2, mul_zero, sub_zero]

lemma equivExterior_prod_of_ortho_list
    {V : Type} [AddCommGroup V] [Module ℝ V] (q : QuadraticForm ℝ V)
    (l : List V)
    (hortho : l.Pairwise (fun u v => QuadraticMap.associated (R := ℝ) q u v = 0)) :
    CliffordAlgebra.equivExterior q ((l.map (CliffordAlgebra.ι q)).prod) =
      (l.map (ExteriorAlgebra.ι ℝ)).prod := by
  induction l with
  | nil => simp [CliffordAlgebra.equivExterior]
  | cons a tl ih =>
    rw [List.pairwise_cons] at hortho
    simp only [List.map_cons, List.prod_cons, CliffordAlgebra.equivExterior,
      CliffordAlgebra.changeFormEquiv_apply]
    rw [CliffordAlgebra.changeForm_ι_mul]
    have hih := ih hortho.2
    simp only [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_apply] at hih
    rw [hih, contractLeft_prod_of_ortho_list q a tl hortho.1, sub_zero]

lemma ι_mul_ι_anticomm_of_ortho
    {V : Type} [AddCommGroup V] [Module ℝ V] (q : QuadraticForm ℝ V)
    {u v : V} (h : QuadraticMap.associated (R := ℝ) q u v = 0) :
    CliffordAlgebra.ι q u * CliffordAlgebra.ι q v =
      -(CliffordAlgebra.ι q v * CliffordAlgebra.ι q u) := by
  have hswap := CliffordAlgebra.ι_mul_ι_add_swap (Q := q) u v
  have hp : QuadraticMap.polar q u v = 0 := by
    have h2 : (2 : ℝ) * QuadraticMap.associated (R := ℝ) q u v = 0 := by rw [h, mul_zero]
    simp only [QuadraticMap.associated_apply, QuadraticMap.polar] at h2 ⊢
    change (2 : ℝ) * (⅟(2 : ℝ) * _) = 0 at h2
    rw [← mul_assoc, mul_invOf_self, one_mul] at h2
    exact h2
  rw [hp, map_zero] at hswap
  exact eq_neg_of_add_eq_zero_left hswap

lemma ext_swap {V : Type} [AddCommGroup V] [Module ℝ V] (u v : V) :
    ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v =
      -(ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ u) :=
  eq_neg_of_add_eq_zero_left (by
    have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := (0 : QuadraticForm ℝ V)) u v
    simp [ExteriorAlgebra.ι] at h ⊢)

lemma one_mem_exteriorPower_zero {V : Type} [AddCommGroup V] [Module ℝ V] :
    (1 : ExteriorAlgebra ℝ V) ∈ ExteriorAlgebra.exteriorPower ℝ 0 V := by
  change (1 : ExteriorAlgebra ℝ V) ∈ (ExteriorAlgebra.ι ℝ).range ^ 0
  rw [pow_zero]
  exact Submodule.one_le.mp le_rfl

lemma prod_mem_exteriorPower
    {V : Type} [AddCommGroup V] [Module ℝ V] (l : List V) :
    (l.map (ExteriorAlgebra.ι ℝ)).prod ∈ ExteriorAlgebra.exteriorPower ℝ l.length V := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    change ExteriorAlgebra.ι ℝ a * (tl.map (ExteriorAlgebra.ι ℝ)).prod ∈
      (ExteriorAlgebra.ι ℝ).range ^ (tl.length + 1)
    rw [pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ a) ih

lemma exterior_ι_mul_ι_mem_two
    {V : Type} [AddCommGroup V] [Module ℝ V] (u v : V) :
    ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v ∈ ExteriorAlgebra.exteriorPower ℝ 2 V := by
  simpa using prod_mem_exteriorPower [u, v]

lemma basis_exteriorAlgebra_pair
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    {a b : Fin (Module.finrank ℝ V)} (hab : a < b) :
    e.ExteriorAlgebra {a, b} = ExteriorAlgebra.ι ℝ (e a) * ExteriorAlgebra.ι ℝ (e b) := by
  have hcard : ({a, b} : Finset (Fin (Module.finrank ℝ V))).card = 2 :=
    Finset.card_pair (ne_of_lt hab)
  rw [ExteriorAlgebra.basis_apply_ofCard e hcard]
  let f := ({a, b} : Finset (Fin (Module.finrank ℝ V))).orderEmbOfFin hcard
  have h0m : f 0 ∈ ({a, b} : Finset _) := Finset.orderEmbOfFin_mem _ hcard 0
  have h1m : f 1 ∈ ({a, b} : Finset _) := Finset.orderEmbOfFin_mem _ hcard 1
  have hlt : f 0 < f 1 := f.strictMono (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0m h1m
  have hf0 : f 0 = a := by
    rcases h0m with h | h
    · exact h
    · exfalso; rcases h1m with h1 | h1 <;> rw [h, h1] at hlt
      · exact not_lt_of_gt hab hlt
      · exact lt_irrefl _ hlt
  have hf1 : f 1 = b := by
    rcases h1m with h | h
    · exfalso; rw [hf0, h] at hlt; exact lt_irrefl _ hlt
    · exact h
  change ExteriorAlgebra.ιMulti ℝ 2 (fun i => e (f i)) = _
  rw [ExteriorAlgebra.ιMulti_apply]
  simp [hf0, hf1]

lemma bivector_basis_mul_decomp
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (q : QuadraticForm ℝ V)
    (e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (hortho : (QuadraticMap.associated (R := ℝ) q).IsOrthoᵢ e)
    (a b c f : Fin (Module.finrank ℝ V)) (hab : a < b) (hcf : c < f) :
    let x := CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e b)
    let y := CliffordAlgebra.ι q (e c) * CliffordAlgebra.ι q (e f)
    let wx := ExteriorAlgebra.ι ℝ (e a) * ExteriorAlgebra.ι ℝ (e b)
    let wy := ExteriorAlgebra.ι ℝ (e c) * ExteriorAlgebra.ι ℝ (e f)
    (∀ A : Finset (Fin (Module.finrank ℝ V)), A.card = 4 →
      e.ExteriorAlgebra.repr (CliffordAlgebra.equivExterior q (x * y)) A =
        e.ExteriorAlgebra.repr (wx * wy) A) ∧
    (CliffordAlgebra.equivExterior q (x * y) - CliffordAlgebra.equivExterior q (y * x) ∈
      ExteriorAlgebra.exteriorPower ℝ 2 V) := by
  intro x y wx wy
  have hanti : ∀ i j : Fin (Module.finrank ℝ V), i ≠ j →
      CliffordAlgebra.ι q (e i) * CliffordAlgebra.ι q (e j) =
        -(CliffordAlgebra.ι q (e j) * CliffordAlgebra.ι q (e i)) :=
    fun i j hij => ι_mul_ι_anticomm_of_ortho q (hortho hij)
  have hsq : ∀ i : Fin (Module.finrank ℝ V),
      CliffordAlgebra.ι q (e i) * CliffordAlgebra.ι q (e i) = algebraMap ℝ _ (q (e i)) :=
    fun i => CliffordAlgebra.ι_sq_scalar q (e i)
  have hpair2 : ∀ i j : Fin (Module.finrank ℝ V), i ≠ j →
      CliffordAlgebra.equivExterior q (CliffordAlgebra.ι q (e i) * CliffordAlgebra.ι q (e j)) =
        ExteriorAlgebra.ι ℝ (e i) * ExteriorAlgebra.ι ℝ (e j) := by
    intro i j hij
    have hp := equivExterior_prod_of_ortho_list q [e i, e j] (List.pairwise_pair.2 (hortho hij))
    simpa using hp
  have hne_ab : a ≠ b := ne_of_lt hab
  have hne_cf : c ≠ f := ne_of_lt hcf
  by_cases hac : a = c
  · subst hac
    by_cases hbf : b = f
    · subst hbf
      have hxy : x * y = algebraMap ℝ _ (-(q (e a) * q (e b))) := by
        calc x * y = CliffordAlgebra.ι q (e a) * (CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e a)) *
              CliffordAlgebra.ι q (e b) := by simp only [x, y, mul_assoc]
          _ = CliffordAlgebra.ι q (e a) * (-(CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e b))) *
              CliffordAlgebra.ι q (e b) := by rw [hanti b a (Ne.symm hne_ab)]
          _ = -((CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e a)) *
              (CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e b))) := by
              simp only [mul_neg, neg_mul, mul_assoc]
          _ = algebraMap ℝ _ (-(q (e a) * q (e b))) := by
              rw [hsq a, hsq b, ← map_mul, ← map_neg]
      have hwxwy : wx * wy = 0 := by
        calc wx * wy = ExteriorAlgebra.ι ℝ (e a) * (ExteriorAlgebra.ι ℝ (e b) * ExteriorAlgebra.ι ℝ (e a)) *
              ExteriorAlgebra.ι ℝ (e b) := by simp only [wx, wy, mul_assoc]
          _ = -(ExteriorAlgebra.ι ℝ (e a) * ExteriorAlgebra.ι ℝ (e a) *
              (ExteriorAlgebra.ι ℝ (e b) * ExteriorAlgebra.ι ℝ (e b))) := by
              rw [ext_swap (e b) (e a)]; simp only [mul_neg, neg_mul, mul_assoc]
          _ = 0 := by rw [ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero]
      constructor
      · intro A hA
        have heq0 : CliffordAlgebra.equivExterior q (x * y) =
            (-(q (e a) * q (e b))) • (1 : ExteriorAlgebra ℝ V) := by
          rw [hxy, Algebra.algebraMap_eq_smul_one, map_smul]
          simp [CliffordAlgebra.equivExterior]
        rw [heq0, hwxwy, map_zero]
        have h0 : (-(q (e a) * q (e b))) • (1 : ExteriorAlgebra ℝ V) ∈
            ExteriorAlgebra.exteriorPower ℝ 0 V :=
          Submodule.smul_mem _ _ one_mem_exteriorPower_zero
        rw [repr_eq_zero_of_mem_exteriorPower e h0 (by omega)]
        simp
      · rw [sub_self]; exact Submodule.zero_mem _
    · have hxy : x * y = (-q (e a)) • (CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e f)) := by
        calc x * y = (CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e b)) *
              (CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e f)) := rfl
          _ = -(CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e a)) *
              (CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e f)) := by rw [hanti a b hne_ab]
          _ = -(CliffordAlgebra.ι q (e b) * (CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e a)) *
              CliffordAlgebra.ι q (e f)) := by simp only [neg_mul, mul_assoc]
          _ = (-q (e a)) • (CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e f)) := by
              rw [hsq a, ← Algebra.commutes (q (e a)) (CliffordAlgebra.ι q (e b)),
                ← Algebra.smul_def, smul_mul_assoc, neg_smul]
      have hyx : y * x = (-q (e a)) • (CliffordAlgebra.ι q (e f) * CliffordAlgebra.ι q (e b)) := by
        calc y * x = (CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e f)) *
              (CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e b)) := rfl
          _ = -(CliffordAlgebra.ι q (e f) * CliffordAlgebra.ι q (e a)) *
              (CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e b)) := by rw [hanti a f hne_cf]
          _ = -(CliffordAlgebra.ι q (e f) * (CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e a)) *
              CliffordAlgebra.ι q (e b)) := by simp only [neg_mul, mul_assoc]
          _ = (-q (e a)) • (CliffordAlgebra.ι q (e f) * CliffordAlgebra.ι q (e b)) := by
              rw [hsq a, ← Algebra.commutes (q (e a)) (CliffordAlgebra.ι q (e f)),
                ← Algebra.smul_def, smul_mul_assoc, neg_smul]
      have hmem1 : CliffordAlgebra.equivExterior q (x * y) ∈ ExteriorAlgebra.exteriorPower ℝ 2 V := by
        rw [hxy, map_smul, hpair2 b f hbf]
        exact Submodule.smul_mem _ _ (exterior_ι_mul_ι_mem_two _ _)
      have hmem2 : CliffordAlgebra.equivExterior q (y * x) ∈ ExteriorAlgebra.exteriorPower ℝ 2 V := by
        rw [hyx, map_smul, hpair2 f b (Ne.symm hbf)]
        exact Submodule.smul_mem _ _ (exterior_ι_mul_ι_mem_two _ _)
      have hwxwy : wx * wy = 0 := by
        calc wx * wy = -(ExteriorAlgebra.ι ℝ (e b) * (ExteriorAlgebra.ι ℝ (e a) * ExteriorAlgebra.ι ℝ (e a)) *
              ExteriorAlgebra.ι ℝ (e f)) := by
              simp only [wx, wy]; rw [ext_swap (e a) (e b)]; simp only [neg_mul, mul_assoc]
          _ = 0 := by rw [ExteriorAlgebra.ι_sq_zero, mul_zero, zero_mul, neg_zero]
      exact ⟨fun A hA => by rw [repr_eq_zero_of_mem_exteriorPower e hmem1 (by omega), hwxwy, map_zero]; simp,
        Submodule.sub_mem _ hmem1 hmem2⟩
  · by_cases haf : a = f
    · subst haf
      have hcb : c ≠ b := ne_of_lt (lt_trans hcf hab)
      have hxy : x * y = q (e a) • (CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e c)) := by
        calc x * y = (CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e b)) *
              (CliffordAlgebra.ι q (e c) * CliffordAlgebra.ι q (e a)) := rfl
          _ = -(CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e a)) *
              (-(CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e c))) := by
              rw [hanti a b hne_ab, hanti c a hne_cf]
          _ = CliffordAlgebra.ι q (e b) * (CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e a)) *
              CliffordAlgebra.ι q (e c) := by simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
          _ = q (e a) • (CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e c)) := by
              rw [hsq a, ← Algebra.commutes (q (e a)) (CliffordAlgebra.ι q (e b)),
                ← Algebra.smul_def, smul_mul_assoc]
      have hyx : y * x = q (e a) • (CliffordAlgebra.ι q (e c) * CliffordAlgebra.ι q (e b)) := by
        calc y * x = CliffordAlgebra.ι q (e c) * (CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e a)) *
              CliffordAlgebra.ι q (e b) := by simp only [x, y, mul_assoc]
          _ = q (e a) • (CliffordAlgebra.ι q (e c) * CliffordAlgebra.ι q (e b)) := by
              rw [hsq a, ← Algebra.commutes (q (e a)) (CliffordAlgebra.ι q (e c)),
                ← Algebra.smul_def, smul_mul_assoc]
      have hmem1 : CliffordAlgebra.equivExterior q (x * y) ∈ ExteriorAlgebra.exteriorPower ℝ 2 V := by
        rw [hxy, map_smul, hpair2 b c (Ne.symm hcb)]
        exact Submodule.smul_mem _ _ (exterior_ι_mul_ι_mem_two _ _)
      have hmem2 : CliffordAlgebra.equivExterior q (y * x) ∈ ExteriorAlgebra.exteriorPower ℝ 2 V := by
        rw [hyx, map_smul, hpair2 c b hcb]
        exact Submodule.smul_mem _ _ (exterior_ι_mul_ι_mem_two _ _)
      have hwxwy : wx * wy = 0 := by
        calc wx * wy = ExteriorAlgebra.ι ℝ (e b) * (ExteriorAlgebra.ι ℝ (e a) * ExteriorAlgebra.ι ℝ (e a)) *
              ExteriorAlgebra.ι ℝ (e c) := by
              simp only [wx, wy]; rw [ext_swap (e a) (e b), ext_swap (e c) (e a)]
              simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
          _ = 0 := by rw [ExteriorAlgebra.ι_sq_zero, mul_zero, zero_mul]
      exact ⟨fun A hA => by rw [repr_eq_zero_of_mem_exteriorPower e hmem1 (by omega), hwxwy, map_zero]; simp,
        Submodule.sub_mem _ hmem1 hmem2⟩
    · by_cases hbc : b = c
      · subst hbc
        have haf' : a ≠ f := ne_of_lt (lt_trans hab hcf)
        have hxy : x * y = q (e b) • (CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e f)) := by
          calc x * y = CliffordAlgebra.ι q (e a) * (CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e b)) *
                CliffordAlgebra.ι q (e f) := by simp only [x, y, mul_assoc]
            _ = q (e b) • (CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e f)) := by
                rw [hsq b, ← Algebra.commutes (q (e b)) (CliffordAlgebra.ι q (e a)),
                  ← Algebra.smul_def, smul_mul_assoc]
        have hyx : y * x = q (e b) • (CliffordAlgebra.ι q (e f) * CliffordAlgebra.ι q (e a)) := by
          calc y * x = (-(CliffordAlgebra.ι q (e f) * CliffordAlgebra.ι q (e b))) *
                (-(CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e a))) := by
                simp only [x, y]; rw [hanti b f hne_cf, hanti a b hne_ab]
            _ = CliffordAlgebra.ι q (e f) * (CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e b)) *
                CliffordAlgebra.ι q (e a) := by simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
            _ = q (e b) • (CliffordAlgebra.ι q (e f) * CliffordAlgebra.ι q (e a)) := by
                rw [hsq b, ← Algebra.commutes (q (e b)) (CliffordAlgebra.ι q (e f)),
                  ← Algebra.smul_def, smul_mul_assoc]
        have hmem1 : CliffordAlgebra.equivExterior q (x * y) ∈ ExteriorAlgebra.exteriorPower ℝ 2 V := by
          rw [hxy, map_smul, hpair2 a f haf']
          exact Submodule.smul_mem _ _ (exterior_ι_mul_ι_mem_two _ _)
        have hmem2 : CliffordAlgebra.equivExterior q (y * x) ∈ ExteriorAlgebra.exteriorPower ℝ 2 V := by
          rw [hyx, map_smul, hpair2 f a (Ne.symm haf')]
          exact Submodule.smul_mem _ _ (exterior_ι_mul_ι_mem_two _ _)
        have hwxwy : wx * wy = 0 := by
          calc wx * wy = ExteriorAlgebra.ι ℝ (e a) * (ExteriorAlgebra.ι ℝ (e b) * ExteriorAlgebra.ι ℝ (e b)) *
                ExteriorAlgebra.ι ℝ (e f) := by simp only [wx, wy, mul_assoc]
            _ = 0 := by rw [ExteriorAlgebra.ι_sq_zero, mul_zero, zero_mul]
        exact ⟨fun A hA => by rw [repr_eq_zero_of_mem_exteriorPower e hmem1 (by omega), hwxwy, map_zero]; simp,
          Submodule.sub_mem _ hmem1 hmem2⟩
      · by_cases hbf : b = f
        · subst hbf
          have hxy : x * y = (-q (e b)) • (CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e c)) := by
            calc x * y = CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e b) *
                  (-(CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e c))) := by
                  simp only [x, y]; rw [hanti c b hne_cf]
              _ = -(CliffordAlgebra.ι q (e a) * (CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e b)) *
                  CliffordAlgebra.ι q (e c)) := by simp only [mul_neg, mul_assoc]
              _ = (-q (e b)) • (CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e c)) := by
                  rw [hsq b, ← Algebra.commutes (q (e b)) (CliffordAlgebra.ι q (e a)),
                    ← Algebra.smul_def, smul_mul_assoc, neg_smul]
          have hyx : y * x = (-q (e b)) • (CliffordAlgebra.ι q (e c) * CliffordAlgebra.ι q (e a)) := by
            calc y * x = CliffordAlgebra.ι q (e c) * CliffordAlgebra.ι q (e b) *
                  (-(CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e a))) := by
                  simp only [x, y]; rw [hanti a b hne_ab]
              _ = -(CliffordAlgebra.ι q (e c) * (CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e b)) *
                  CliffordAlgebra.ι q (e a)) := by simp only [mul_neg, mul_assoc]
              _ = (-q (e b)) • (CliffordAlgebra.ι q (e c) * CliffordAlgebra.ι q (e a)) := by
                  rw [hsq b, ← Algebra.commutes (q (e b)) (CliffordAlgebra.ι q (e c)),
                    ← Algebra.smul_def, smul_mul_assoc, neg_smul]
          have hmem1 : CliffordAlgebra.equivExterior q (x * y) ∈ ExteriorAlgebra.exteriorPower ℝ 2 V := by
            rw [hxy, map_smul, hpair2 a c hac]
            exact Submodule.smul_mem _ _ (exterior_ι_mul_ι_mem_two _ _)
          have hmem2 : CliffordAlgebra.equivExterior q (y * x) ∈ ExteriorAlgebra.exteriorPower ℝ 2 V := by
            rw [hyx, map_smul, hpair2 c a (Ne.symm hac)]
            exact Submodule.smul_mem _ _ (exterior_ι_mul_ι_mem_two _ _)
          have hwxwy : wx * wy = 0 := by
            calc wx * wy = -(ExteriorAlgebra.ι ℝ (e a) * (ExteriorAlgebra.ι ℝ (e b) * ExteriorAlgebra.ι ℝ (e b)) *
                  ExteriorAlgebra.ι ℝ (e c)) := by
                  simp only [wx, wy]; rw [ext_swap (e c) (e b)]; simp only [mul_neg, mul_assoc]
              _ = 0 := by rw [ExteriorAlgebra.ι_sq_zero, mul_zero, zero_mul, neg_zero]
          exact ⟨fun A hA => by rw [repr_eq_zero_of_mem_exteriorPower e hmem1 (by omega), hwxwy, map_zero]; simp,
            Submodule.sub_mem _ hmem1 hmem2⟩
        · have hpw4 : ([e a, e b, e c, e f] : List V).Pairwise
              (fun u v => QuadraticMap.associated (R := ℝ) q u v = 0) := by
            refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, List.pairwise_pair.2 (hortho hne_cf)⟩⟩
            · intro v hv
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact hortho hne_ab
              · exact hortho hac
              · exact hortho haf
            · intro v hv
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact hortho hbc
              · exact hortho hbf
          have heq : CliffordAlgebra.equivExterior q (x * y) = wx * wy := by
            have h4 := equivExterior_prod_of_ortho_list q [e a, e b, e c, e f] hpw4
            simpa [x, y, wx, wy, mul_assoc] using h4
          have hcomm : x * y = y * x := by
            calc x * y = CliffordAlgebra.ι q (e a) * (CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e c)) *
                  CliffordAlgebra.ι q (e f) := by simp only [x, y, mul_assoc]
              _ = -((CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e c)) *
                  (CliffordAlgebra.ι q (e b) * CliffordAlgebra.ι q (e f))) := by
                  rw [hanti b c hbc]; simp only [mul_neg, neg_mul, mul_assoc]
              _ = -(CliffordAlgebra.ι q (e c) * (CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e f)) *
                  CliffordAlgebra.ι q (e b)) := by
                  rw [hanti a c hac, hanti b f hbf]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
              _ = y * x := by
                  rw [hanti a f haf]; simp only [y, x, mul_neg, neg_mul, neg_neg, mul_assoc]
          exact ⟨fun A _ => by rw [heq], by rw [hcomm, sub_self]; exact Submodule.zero_mem _⟩

lemma bivector_mul_decomp
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (q : QuadraticForm ℝ V)
    (e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (hortho : (QuadraticMap.associated (R := ℝ) q).IsOrthoᵢ e)
    {x y : CliffordAlgebra q}
    (hx : CliffordAlgebra.equivExterior q x ∈ ExteriorAlgebra.exteriorPower ℝ 2 V)
    (hy : CliffordAlgebra.equivExterior q y ∈ ExteriorAlgebra.exteriorPower ℝ 2 V) :
    (∀ A : Finset (Fin (Module.finrank ℝ V)), A.card = 4 →
      e.ExteriorAlgebra.repr (CliffordAlgebra.equivExterior q (x * y)) A =
        e.ExteriorAlgebra.repr (CliffordAlgebra.equivExterior q x * CliffordAlgebra.equivExterior q y) A) ∧
    (CliffordAlgebra.equivExterior q (x * y) - CliffordAlgebra.equivExterior q (y * x) ∈
      ExteriorAlgebra.exteriorPower ℝ 2 V) := by
  let b2 := e.exteriorPower 2
  have hrep : ∀ z : CliffordAlgebra q,
      CliffordAlgebra.equivExterior q z ∈ ExteriorAlgebra.exteriorPower ℝ 2 V →
      ∃ c : Set.powersetCard (Fin (Module.finrank ℝ V)) 2 → ℝ,
        CliffordAlgebra.equivExterior q z = ∑ s, c s • e.ExteriorAlgebra s.1 ∧
        z = ∑ s, c s • (CliffordAlgebra.equivExterior q).symm (e.ExteriorAlgebra s.1) := by
    intro z hz
    refine ⟨fun s => b2.repr ⟨CliffordAlgebra.equivExterior q z, hz⟩ s, ?_, ?_⟩
    · have h1 := b2.sum_repr ⟨CliffordAlgebra.equivExterior q z, hz⟩
      have h2 := congrArg (Subtype.val : ExteriorAlgebra.exteriorPower ℝ 2 V → ExteriorAlgebra ℝ V) h1
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h2
      conv_lhs => rw [← h2]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [ExteriorAlgebra.basis_eq_coe_basis e s]
    · have h1 := b2.sum_repr ⟨CliffordAlgebra.equivExterior q z, hz⟩
      have h2 := congrArg (Subtype.val : ExteriorAlgebra.exteriorPower ℝ 2 V → ExteriorAlgebra ℝ V) h1
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h2
      have h3 := congrArg (CliffordAlgebra.equivExterior q).symm h2
      simp only [LinearEquiv.symm_apply_apply, map_sum, map_smul] at h3
      conv_lhs => rw [← h3]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [ExteriorAlgebra.basis_eq_coe_basis e s]
  obtain ⟨cx, hwx, hxz⟩ := hrep x hx
  obtain ⟨cy, hwy, hyz⟩ := hrep y hy
  have hbasis_symm : ∀ s : Set.powersetCard (Fin (Module.finrank ℝ V)) 2,
      ∃ a b : Fin (Module.finrank ℝ V), a < b ∧
        e.ExteriorAlgebra s.1 = ExteriorAlgebra.ι ℝ (e a) * ExteriorAlgebra.ι ℝ (e b) ∧
        (CliffordAlgebra.equivExterior q).symm (e.ExteriorAlgebra s.1) =
          CliffordAlgebra.ι q (e a) * CliffordAlgebra.ι q (e b) := by
    intro s
    obtain ⟨u, v, huv, hs⟩ := Finset.card_eq_two.1 s.2
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · refine ⟨u, v, hlt, ?_, ?_⟩
      · rw [hs, basis_exteriorAlgebra_pair e hlt]
      · rw [hs, basis_exteriorAlgebra_pair e hlt]
        have hp := equivExterior_prod_of_ortho_list q [e u, e v] (List.pairwise_pair.2 (hortho huv))
        have hp' : CliffordAlgebra.equivExterior q (CliffordAlgebra.ι q (e u) * CliffordAlgebra.ι q (e v)) =
            ExteriorAlgebra.ι ℝ (e u) * ExteriorAlgebra.ι ℝ (e v) := by simpa using hp
        rw [← hp', LinearEquiv.symm_apply_apply]
    · refine ⟨v, u, hgt, ?_, ?_⟩
      · have hs' : s.1 = {v, u} := by rw [hs, Finset.pair_comm]
        rw [hs', basis_exteriorAlgebra_pair e hgt]
      · have hs' : s.1 = {v, u} := by rw [hs, Finset.pair_comm]
        rw [hs', basis_exteriorAlgebra_pair e hgt]
        have hp := equivExterior_prod_of_ortho_list q [e v, e u] (List.pairwise_pair.2 (hortho (Ne.symm huv)))
        have hp' : CliffordAlgebra.equivExterior q (CliffordAlgebra.ι q (e v) * CliffordAlgebra.ι q (e u)) =
            ExteriorAlgebra.ι ℝ (e v) * ExteriorAlgebra.ι ℝ (e u) := by simpa using hp
        rw [← hp', LinearEquiv.symm_apply_apply]
  constructor
  · intro A hA
    rw [hwx, hwy, hxz, hyz]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
      Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    obtain ⟨a, b, hab, hse, hsc⟩ := hbasis_symm s
    obtain ⟨c, f, hcf, hte, htc⟩ := hbasis_symm t
    rw [hsc, htc, hse, hte]
    exact (bivector_basis_mul_decomp q e hortho a b c f hab hcf).1 A hA
  · rw [hxz, hyz]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
      Finset.smul_sum]
    have hsw : (∑ t, ∑ s, cy t • cx s • CliffordAlgebra.equivExterior q
        ((CliffordAlgebra.equivExterior q).symm (e.ExteriorAlgebra s.1) *
          (CliffordAlgebra.equivExterior q).symm (e.ExteriorAlgebra t.1))) =
      (∑ s, ∑ t, cy t • cx s • CliffordAlgebra.equivExterior q
        ((CliffordAlgebra.equivExterior q).symm (e.ExteriorAlgebra s.1) *
          (CliffordAlgebra.equivExterior q).symm (e.ExteriorAlgebra t.1))) :=
      Finset.sum_comm
    rw [hsw]
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [smul_comm (cy t) (cx s), ← smul_sub, ← smul_sub]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    obtain ⟨a, b, hab, _, hsc⟩ := hbasis_symm s
    obtain ⟨c, f, hcf, _, htc⟩ := hbasis_symm t
    rw [hsc, htc]
    exact (bivector_basis_mul_decomp q e hortho a b c f hab hcf).2

lemma bivector_wedge_self_eq_zero
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (q : QuadraticForm ℝ V)
    {b : CliffordAlgebra q}
    (hb : CliffordAlgebra.equivExterior q b ∈ ExteriorAlgebra.exteriorPower ℝ 2 V)
    (hsq : b ^ 2 = -1) :
    CliffordAlgebra.equivExterior q b * CliffordAlgebra.equivExterior q b = 0 := by
  obtain ⟨e, hortho⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (⟨fun x y => QuadraticMap.associated_isSymm ℝ q x y⟩ : (QuadraticMap.associated (R := ℝ) q).IsSymm)
  have h4 : CliffordAlgebra.equivExterior q b * CliffordAlgebra.equivExterior q b ∈
      ExteriorAlgebra.exteriorPower ℝ 4 V := by
    change _ ∈ (ExteriorAlgebra.ι ℝ).range ^ 4
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    exact Submodule.mul_mem_mul hb hb
  apply e.ExteriorAlgebra.repr.injective
  ext A
  rw [map_zero, Finsupp.zero_apply]
  by_cases hA : A.card = 4
  · rw [← (bivector_mul_decomp q e hortho hb hb).1 A hA, ← pow_two, hsq, map_neg]
    have h1 : CliffordAlgebra.equivExterior q (1 : CliffordAlgebra q) = 1 := by
      simp [CliffordAlgebra.equivExterior]
    rw [h1, map_neg, Finsupp.neg_apply,
      repr_eq_zero_of_mem_exteriorPower e one_mem_exteriorPower_zero (by omega), neg_zero]
  · exact repr_eq_zero_of_mem_exteriorPower e h4 hA

lemma bivector_comm_exterior
    {V : Type} [AddCommGroup V] [Module ℝ V]
    {x y : ExteriorAlgebra ℝ V}
    (hx : x ∈ ExteriorAlgebra.exteriorPower ℝ 2 V)
    (hy : y ∈ ExteriorAlgebra.exteriorPower ℝ 2 V) :
    x * y = y * x := by
  have hcomm_vec : ∀ u v : V, ∀ z ∈ ExteriorAlgebra.exteriorPower ℝ 2 V,
      (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v) * z =
        z * (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v) := by
    intro u v z hz
    change z ∈ (ExteriorAlgebra.ι ℝ).range ^ 2 at hz
    rw [pow_two] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro x₁ hx₁ x₂ hx₂
      rcases hx₁ with ⟨a, rfl⟩
      rcases hx₂ with ⟨b, rfl⟩
      calc (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v) * (ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b)
          = -(ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ a * (ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ b)) := by
            rw [mul_assoc, ← mul_assoc (ExteriorAlgebra.ι ℝ v), ext_swap v a]; simp only [neg_mul, mul_neg, mul_assoc]
        _ = (ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ u) * (ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ b) := by
            rw [ext_swap u a]; simp only [neg_mul, neg_neg]
        _ = -(ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ u * (ExteriorAlgebra.ι ℝ b * ExteriorAlgebra.ι ℝ v)) := by
            rw [ext_swap v b]; simp only [mul_neg]
        _ = (ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b) * (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v) := by
            rw [mul_assoc, ← mul_assoc (ExteriorAlgebra.ι ℝ u), ext_swap u b]; simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
    · intro z₁ z₂ hz₁ hz₂; rw [mul_add, add_mul, hz₁, hz₂]
  change x ∈ (ExteriorAlgebra.ι ℝ).range ^ 2 at hx
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro x₁ hx₁ x₂ hx₂
    rcases hx₁ with ⟨u, rfl⟩
    rcases hx₂ with ⟨v, rfl⟩
    exact hcomm_vec u v y hy
  · intro x₁ x₂ hx₁ hx₂; rw [add_mul, mul_add, hx₁, hx₂]

lemma bivector_wedge_eq_zero
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (q : QuadraticForm ℝ V)
    {b₁ b₂ : CliffordAlgebra q}
    (hb₁ : CliffordAlgebra.equivExterior q b₁ ∈ ExteriorAlgebra.exteriorPower ℝ 2 V)
    (hb₂ : CliffordAlgebra.equivExterior q b₂ ∈ ExteriorAlgebra.exteriorPower ℝ 2 V)
    (hanti : b₁ * b₂ = -(b₂ * b₁)) :
    CliffordAlgebra.equivExterior q b₁ * CliffordAlgebra.equivExterior q b₂ = 0 := by
  obtain ⟨e, hortho⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (⟨fun x y => QuadraticMap.associated_isSymm ℝ q x y⟩ : (QuadraticMap.associated (R := ℝ) q).IsSymm)
  have h4 : CliffordAlgebra.equivExterior q b₁ * CliffordAlgebra.equivExterior q b₂ ∈
      ExteriorAlgebra.exteriorPower ℝ 4 V := by
    change _ ∈ (ExteriorAlgebra.ι ℝ).range ^ 4
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    exact Submodule.mul_mem_mul hb₁ hb₂
  apply e.ExteriorAlgebra.repr.injective
  ext A
  rw [map_zero, Finsupp.zero_apply]
  by_cases hA : A.card = 4
  · have h1 := (bivector_mul_decomp q e hortho hb₁ hb₂).1 A hA
    have h2 := (bivector_mul_decomp q e hortho hb₂ hb₁).1 A hA
    rw [bivector_comm_exterior hb₂ hb₁] at h2
    have h3 : e.ExteriorAlgebra.repr (CliffordAlgebra.equivExterior q (b₁ * b₂)) A =
        -(e.ExteriorAlgebra.repr (CliffordAlgebra.equivExterior q (b₂ * b₁)) A) := by
      rw [hanti, map_neg, map_neg, Finsupp.neg_apply]
    linarith
  · exact repr_eq_zero_of_mem_exteriorPower e h4 hA

lemma bivector_mul_mem_grade2
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (q : QuadraticForm ℝ V)
    {b₁ b₂ : CliffordAlgebra q}
    (hb₁ : CliffordAlgebra.equivExterior q b₁ ∈ ExteriorAlgebra.exteriorPower ℝ 2 V)
    (hb₂ : CliffordAlgebra.equivExterior q b₂ ∈ ExteriorAlgebra.exteriorPower ℝ 2 V)
    (hanti : b₁ * b₂ = -(b₂ * b₁)) :
    CliffordAlgebra.equivExterior q (b₁ * b₂) ∈ ExteriorAlgebra.exteriorPower ℝ 2 V := by
  obtain ⟨e, hortho⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (⟨fun x y => QuadraticMap.associated_isSymm ℝ q x y⟩ : (QuadraticMap.associated (R := ℝ) q).IsSymm)
  have hsub := (bivector_mul_decomp q e hortho hb₁ hb₂).2
  have h2 : CliffordAlgebra.equivExterior q (b₁ * b₂) - CliffordAlgebra.equivExterior q (b₂ * b₁) =
      (2 : ℝ) • CliffordAlgebra.equivExterior q (b₁ * b₂) := by
    have hba : b₂ * b₁ = -(b₁ * b₂) := by rw [hanti, neg_neg]
    rw [hba, map_neg, sub_neg_eq_add, two_smul]
  rw [h2] at hsub
  have hhalf := Submodule.smul_mem _ (2⁻¹ : ℝ) hsub
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at hhalf

-- Part 5A: Simplicity of nonzero ω ∈ ⋀²V with ω * ω = 0

lemma basis_exteriorAlgebra_four_ne_zero
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    {a b c d : Fin (Module.finrank ℝ V)}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    e.ExteriorAlgebra.repr
      (ExteriorAlgebra.ι ℝ (e a) * ExteriorAlgebra.ι ℝ (e b) *
        ExteriorAlgebra.ι ℝ (e c) * ExteriorAlgebra.ι ℝ (e d)) {a, b, c, d} ≠ 0 := by
  have hprod_pair : ∀ u v : Fin (Module.finrank ℝ V), u ≠ v →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ExteriorAlgebra.ι ℝ (e u) * ExteriorAlgebra.ι ℝ (e v) = σ • e.ExteriorAlgebra {u, v} := by
    intro u v huv
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_smul, basis_exteriorAlgebra_pair e h]⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [ext_swap, ← basis_exteriorAlgebra_pair e h, Finset.pair_comm, neg_one_smul]
  obtain ⟨σ1, hσ1, h1⟩ := hprod_pair a b hab
  obtain ⟨σ2, hσ2, h2⟩ := hprod_pair c d hcd
  have hcard1 : ({a, b} : Finset _).card = 2 := Finset.card_pair hab
  have hcard2 : ({c, d} : Finset _).card = 2 := Finset.card_pair hcd
  let s1 : Set.powersetCard (Fin (Module.finrank ℝ V)) 2 := ⟨{a, b}, hcard1⟩
  let s2 : Set.powersetCard (Fin (Module.finrank ℝ V)) 2 := ⟨{c, d}, hcard2⟩
  have hdisj : Disjoint s1.1 s2.1 := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [s1, s2, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> exact absurd h (by assumption)
  have hmul : e.ExteriorAlgebra s1.1 * e.ExteriorAlgebra s2.1 =
      (((Set.powersetCard.permOfDisjoint hdisj).sign : ℤ) : ℝ) •
        e.ExteriorAlgebra (Set.powersetCard.disjUnion hdisj).1 := by
    have h := ExteriorAlgebra.basis_mul_of_disjoint e s1 s2 hdisj
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ] at h
    exact h
  have hunion : (Set.powersetCard.disjUnion hdisj).1 = ({a, b, c, d} : Finset _) := by
    ext x
    simp only [Set.powersetCard.disjUnion, s1, s2, Finset.mem_disjUnion, Finset.mem_insert, Finset.mem_singleton]; tauto
  have h12 : ExteriorAlgebra.ι ℝ (e a) * ExteriorAlgebra.ι ℝ (e b) *
      ExteriorAlgebra.ι ℝ (e c) * ExteriorAlgebra.ι ℝ (e d) =
      (σ1 * σ2 * (((Set.powersetCard.permOfDisjoint hdisj).sign : ℤ) : ℝ)) •
        e.ExteriorAlgebra {a, b, c, d} := by
    calc ExteriorAlgebra.ι ℝ (e a) * ExteriorAlgebra.ι ℝ (e b) *
          ExteriorAlgebra.ι ℝ (e c) * ExteriorAlgebra.ι ℝ (e d)
        = (ExteriorAlgebra.ι ℝ (e a) * ExteriorAlgebra.ι ℝ (e b)) *
          (ExteriorAlgebra.ι ℝ (e c) * ExteriorAlgebra.ι ℝ (e d)) := by simp only [mul_assoc]
      _ = (σ1 • e.ExteriorAlgebra s1.1) * (σ2 • e.ExteriorAlgebra s2.1) := by rw [h1, h2]
      _ = (σ1 * σ2) • (e.ExteriorAlgebra s1.1 * e.ExteriorAlgebra s2.1) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = (σ1 * σ2 * (((Set.powersetCard.permOfDisjoint hdisj).sign : ℤ) : ℝ)) •
          e.ExteriorAlgebra {a, b, c, d} := by
          rw [hmul, hunion, smul_smul]
  rw [h12, map_smul, Finsupp.smul_apply, e.ExteriorAlgebra.repr_self, Finsupp.single_eq_same]
  have hne1 : σ1 ≠ 0 := by rcases hσ1 with rfl | rfl <;> norm_num
  have hne2 : σ2 ≠ 0 := by rcases hσ2 with rfl | rfl <;> norm_num
  have hne3 : (((Set.powersetCard.permOfDisjoint hdisj).sign : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (Units.ne_zero _)
  simp [smul_eq_mul, hne1, hne2, hne3]

private lemma repr_mul_pair_eq_zero_of_not_subset
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (S : Finset (Fin (Module.finrank ℝ V)))
    {s t : Set.powersetCard (Fin (Module.finrank ℝ V)) 2}
    (hnot : ¬(s.1 ⊆ S ∧ t.1 ⊆ S)) :
    e.ExteriorAlgebra.repr (e.ExteriorAlgebra s.1 * e.ExteriorAlgebra t.1) S = 0 := by
  by_cases hdisj : Disjoint s.1 t.1
  · have hmul := ExteriorAlgebra.basis_mul_of_disjoint e s t hdisj
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ] at hmul
    rw [hmul, map_smul, Finsupp.smul_apply, e.ExteriorAlgebra.repr_self, Finsupp.single_apply]
    have hne : (Set.powersetCard.disjUnion hdisj).1 ≠ S := by
      intro heq
      apply hnot
      rw [← heq]
      constructor
      · intro x hx; simp [Set.powersetCard.disjUnion, hx]
      · intro x hx; simp [Set.powersetCard.disjUnion, hx]
    rw [ite_eq_right_iff.2 (fun h => absurd h hne), smul_zero]
  · rw [ExteriorAlgebra.basis_mul_of_not_disjoint e s t hdisj, map_zero, Finsupp.zero_apply]


private lemma repr_sum_mul_sum_eq_zero
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (S : Finset (Fin (Module.finrank ℝ V)))
    (f : Set.powersetCard (Fin (Module.finrank ℝ V)) 2 → ℝ)
    (T₁ T₂ : Finset (Set.powersetCard (Fin (Module.finrank ℝ V)) 2))
    (hnot : ∀ s ∈ T₁, ∀ t ∈ T₂, ¬(s.1 ⊆ S ∧ t.1 ⊆ S)) :
    e.ExteriorAlgebra.repr
      ((∑ s ∈ T₁, f s • e.ExteriorAlgebra s.1) *
        (∑ t ∈ T₂, f t • e.ExteriorAlgebra t.1)) S = 0 := by
  rw [Finset.sum_mul, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
    repr_mul_pair_eq_zero_of_not_subset e S (hnot s hs t ht), smul_zero, smul_zero]

private lemma ext_pair_mul_zero_of_shared
    {V : Type} [AddCommGroup V] [Module ℝ V] (x y z : V) :
    (ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y) * (ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ z) = 0 ∧
    (ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y) * (ExteriorAlgebra.ι ℝ z * ExteriorAlgebra.ι ℝ x) = 0 ∧
    (ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ x) * (ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ z) = 0 ∧
    (ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ x) * (ExteriorAlgebra.ι ℝ z * ExteriorAlgebra.ι ℝ x) = 0 := by
  have h1 : (ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y) * (ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ z) = 0 := by
    calc ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y * (ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ z)
        = ExteriorAlgebra.ι ℝ x * (ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ x) * ExteriorAlgebra.ι ℝ z := by simp only [mul_assoc]
      _ = -(ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ z) := by
          rw [ext_swap y x]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = 0 := by rw [ExteriorAlgebra.ι_sq_zero, zero_mul, zero_mul, neg_zero]
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [ext_swap z x, mul_neg, h1, neg_zero]
  · rw [ext_swap y x, neg_mul, h1, neg_zero]
  · rw [ext_swap y x, ext_swap z x, neg_mul, mul_neg, neg_neg, h1]

private lemma six_bivector_sq
    {V : Type} [AddCommGroup V] [Module ℝ V] (ea eb ep eq_ : V)
    (cab cap caq cbp cbq cpq : ℝ) :
    let X : ExteriorAlgebra ℝ V :=
      (cab • (ExteriorAlgebra.ι ℝ ea * ExteriorAlgebra.ι ℝ eb) +
       cpq • (ExteriorAlgebra.ι ℝ ep * ExteriorAlgebra.ι ℝ eq_)) +
      (cap • (ExteriorAlgebra.ι ℝ ea * ExteriorAlgebra.ι ℝ ep) +
       cbq • (ExteriorAlgebra.ι ℝ eb * ExteriorAlgebra.ι ℝ eq_)) +
      (caq • (ExteriorAlgebra.ι ℝ ea * ExteriorAlgebra.ι ℝ eq_) +
       cbp • (ExteriorAlgebra.ι ℝ eb * ExteriorAlgebra.ι ℝ ep))
    X * X = (2 * (cab * cpq - cap * cbq + caq * cbp)) •
      (ExteriorAlgebra.ι ℝ ea * ExteriorAlgebra.ι ℝ eb *
        ExteriorAlgebra.ι ℝ ep * ExteriorAlgebra.ι ℝ eq_) := by
  intro X
  set A : ExteriorAlgebra ℝ V :=
    cab • (ExteriorAlgebra.ι ℝ ea * ExteriorAlgebra.ι ℝ eb) +
    cpq • (ExteriorAlgebra.ι ℝ ep * ExteriorAlgebra.ι ℝ eq_)
  set B : ExteriorAlgebra ℝ V :=
    cap • (ExteriorAlgebra.ι ℝ ea * ExteriorAlgebra.ι ℝ ep) +
    cbq • (ExteriorAlgebra.ι ℝ eb * ExteriorAlgebra.ι ℝ eq_)
  set C : ExteriorAlgebra ℝ V :=
    caq • (ExteriorAlgebra.ι ℝ ea * ExteriorAlgebra.ι ℝ eq_) +
    cbp • (ExteriorAlgebra.ι ℝ eb * ExteriorAlgebra.ι ℝ ep)
  set P : ExteriorAlgebra ℝ V :=
    ExteriorAlgebra.ι ℝ ea * ExteriorAlgebra.ι ℝ eb *
      ExteriorAlgebra.ι ℝ ep * ExteriorAlgebra.ι ℝ eq_
  have hAB : A * B = 0 := by
    simp only [A, B, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      (ext_pair_mul_zero_of_shared ea eb ep).1,
      (ext_pair_mul_zero_of_shared eb ea eq_).2.2.1,
      (ext_pair_mul_zero_of_shared ep eq_ ea).2.1,
      (ext_pair_mul_zero_of_shared eq_ ep eb).2.2.2, smul_zero, add_zero]
  have hBA : B * A = 0 := by
    simp only [A, B, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      (ext_pair_mul_zero_of_shared ea ep eb).1,
      (ext_pair_mul_zero_of_shared ep ea eq_).2.2.1,
      (ext_pair_mul_zero_of_shared eb eq_ ea).2.1,
      (ext_pair_mul_zero_of_shared eq_ eb ep).2.2.2, smul_zero, add_zero]
  have hAC : A * C = 0 := by
    simp only [A, C, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      (ext_pair_mul_zero_of_shared ea eb eq_).1,
      (ext_pair_mul_zero_of_shared eb ea ep).2.2.1,
      (ext_pair_mul_zero_of_shared eq_ ep ea).2.2.2,
      (ext_pair_mul_zero_of_shared ep eq_ eb).2.1, smul_zero, add_zero]
  have hCA : C * A = 0 := by
    simp only [A, C, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      (ext_pair_mul_zero_of_shared ea eq_ eb).1,
      (ext_pair_mul_zero_of_shared eq_ ea ep).2.2.2,
      (ext_pair_mul_zero_of_shared eb ep ea).2.1,
      (ext_pair_mul_zero_of_shared ep eb eq_).2.2.1, smul_zero, add_zero]
  have hBC : B * C = 0 := by
    simp only [B, C, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      (ext_pair_mul_zero_of_shared ea ep eq_).1,
      (ext_pair_mul_zero_of_shared ep ea eb).2.2.2,
      (ext_pair_mul_zero_of_shared eq_ eb ea).2.2.2,
      (ext_pair_mul_zero_of_shared eb eq_ ep).1, smul_zero, add_zero]
  have hCB : C * B = 0 := by
    simp only [B, C, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      (ext_pair_mul_zero_of_shared ea eq_ ep).1,
      (ext_pair_mul_zero_of_shared eq_ ea eb).2.2.2,
      (ext_pair_mul_zero_of_shared ep eb ea).2.2.2,
      (ext_pair_mul_zero_of_shared eb ep eq_).1, smul_zero, add_zero]
  have h1 : (ExteriorAlgebra.ι ℝ ea * ExteriorAlgebra.ι ℝ ep) *
      (ExteriorAlgebra.ι ℝ eb * ExteriorAlgebra.ι ℝ eq_) = -P := by
    calc ExteriorAlgebra.ι ℝ ea * ExteriorAlgebra.ι ℝ ep *
          (ExteriorAlgebra.ι ℝ eb * ExteriorAlgebra.ι ℝ eq_)
        = ExteriorAlgebra.ι ℝ ea * (ExteriorAlgebra.ι ℝ ep * ExteriorAlgebra.ι ℝ eb) *
            ExteriorAlgebra.ι ℝ eq_ := by simp only [mul_assoc]
      _ = -P := by rw [ext_swap ep eb]; simp only [P, mul_neg, neg_mul, mul_assoc]
  have h2 : (ExteriorAlgebra.ι ℝ ea * ExteriorAlgebra.ι ℝ eq_) *
      (ExteriorAlgebra.ι ℝ eb * ExteriorAlgebra.ι ℝ ep) = P := by
    calc ExteriorAlgebra.ι ℝ ea * ExteriorAlgebra.ι ℝ eq_ *
          (ExteriorAlgebra.ι ℝ eb * ExteriorAlgebra.ι ℝ ep)
        = ExteriorAlgebra.ι ℝ ea * (ExteriorAlgebra.ι ℝ eq_ * ExteriorAlgebra.ι ℝ eb) *
            ExteriorAlgebra.ι ℝ ep := by simp only [mul_assoc]
      _ = -(ExteriorAlgebra.ι ℝ ea * ExteriorAlgebra.ι ℝ eb *
            (ExteriorAlgebra.ι ℝ eq_ * ExteriorAlgebra.ι ℝ ep)) := by
          rw [ext_swap eq_ eb]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = P := by rw [ext_swap eq_ ep]; simp only [P, mul_neg, neg_neg, mul_assoc]
  have hAA : A * A = (2 * (cab * cpq)) • P := by
    have hcomm : (ExteriorAlgebra.ι ℝ ep * ExteriorAlgebra.ι ℝ eq_) *
        (ExteriorAlgebra.ι ℝ ea * ExteriorAlgebra.ι ℝ eb) = P := by
      rw [bivector_comm_exterior (exterior_ι_mul_ι_mem_two _ _) (exterior_ι_mul_ι_mem_two _ _)]
      simp only [P, mul_assoc]
    simp only [A, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      (ext_pair_mul_zero_of_shared ea eb eb).1, (ext_pair_mul_zero_of_shared ep eq_ eq_).1,
      smul_zero, zero_add, add_zero, hcomm]
    rw [show ExteriorAlgebra.ι ℝ ea * ExteriorAlgebra.ι ℝ eb *
        (ExteriorAlgebra.ι ℝ ep * ExteriorAlgebra.ι ℝ eq_) = P by simp only [P, mul_assoc]]
    module
  have hBB : B * B = (-(2 * (cap * cbq))) • P := by
    have hcomm : (ExteriorAlgebra.ι ℝ eb * ExteriorAlgebra.ι ℝ eq_) *
        (ExteriorAlgebra.ι ℝ ea * ExteriorAlgebra.ι ℝ ep) = -P := by
      rw [bivector_comm_exterior (exterior_ι_mul_ι_mem_two _ _) (exterior_ι_mul_ι_mem_two _ _), h1]
    simp only [B, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      (ext_pair_mul_zero_of_shared ea ep ep).1, (ext_pair_mul_zero_of_shared eb eq_ eq_).1,
      smul_zero, zero_add, add_zero, h1, hcomm]
    module
  have hCC : C * C = (2 * (caq * cbp)) • P := by
    have hcomm : (ExteriorAlgebra.ι ℝ eb * ExteriorAlgebra.ι ℝ ep) *
        (ExteriorAlgebra.ι ℝ ea * ExteriorAlgebra.ι ℝ eq_) = P := by
      rw [bivector_comm_exterior (exterior_ι_mul_ι_mem_two _ _) (exterior_ι_mul_ι_mem_two _ _), h2]
    simp only [C, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      (ext_pair_mul_zero_of_shared ea eq_ eq_).1, (ext_pair_mul_zero_of_shared eb ep ep).1,
      smul_zero, zero_add, add_zero, h2, hcomm]
    module
  change (A + B + C) * (A + B + C) = _
  calc (A + B + C) * (A + B + C)
      = A * A + A * B + A * C + (B * A + B * B + B * C) + (C * A + C * B + C * C) := by
        simp only [add_mul, mul_add]; abel
    _ = A * A + B * B + C * C := by rw [hAB, hAC, hBA, hBC, hCA, hCB]; abel
    _ = (2 * (cab * cpq - cap * cbq + caq * cbp)) • P := by rw [hAA, hBB, hCC]; module


private lemma plucker_rel_of_wedge_sq_zero
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ω : ExteriorAlgebra ℝ V}
    (hsq : ω * ω = 0)
    (e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (c : Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ)
    (hc_def : ∀ p q, c p q = if p < q then e.ExteriorAlgebra.repr ω {p, q}
      else if q < p then -(e.ExteriorAlgebra.repr ω {q, p}) else 0)
    (hc_skew : ∀ p q, c q p = -c p q)
    (hc_self : ∀ p, c p p = 0)
    (hω_sum_pairs : ω = ∑ s : (Set.powersetCard (Fin (Module.finrank ℝ V)) 2),
      e.ExteriorAlgebra.repr ω s.1 • e.ExteriorAlgebra s.1)
    {a b : Fin (Module.finrank ℝ V)} (hab : a < b) :
    ∀ p q : Fin (Module.finrank ℝ V),
      c p b * c a q - c q b * c a p = c a b * c p q := by
  intro p q
  by_cases hpa : p = a
  · rw [hpa, hc_self a]; ring
  by_cases hpb : p = b
  · rw [hpb, hc_self b, hc_skew b q]; ring
  by_cases hqa : q = a
  · rw [hqa, hc_self a, hc_skew a p]; ring
  by_cases hqb : q = b
  · rw [hqb, hc_self b, hc_skew b p]; ring
  by_cases hpq : p = q
  · rw [hpq, hc_self q]; ring
  let S : Finset (Fin (Module.finrank ℝ V)) := {a, b, p, q}
  have hrepr0 : e.ExteriorAlgebra.repr (ω * ω) S = 0 := by rw [hsq, map_zero, Finsupp.zero_apply]
  let ωS : ExteriorAlgebra ℝ V :=
    (c a b • (ExteriorAlgebra.ι ℝ (e a) * ExteriorAlgebra.ι ℝ (e b)) +
     c p q • (ExteriorAlgebra.ι ℝ (e p) * ExteriorAlgebra.ι ℝ (e q))) +
    (c a p • (ExteriorAlgebra.ι ℝ (e a) * ExteriorAlgebra.ι ℝ (e p)) +
     c b q • (ExteriorAlgebra.ι ℝ (e b) * ExteriorAlgebra.ι ℝ (e q))) +
    (c a q • (ExteriorAlgebra.ι ℝ (e a) * ExteriorAlgebra.ι ℝ (e q)) +
     c b p • (ExteriorAlgebra.ι ℝ (e b) * ExteriorAlgebra.ι ℝ (e p)))
  have hpair_eq : ∀ u v : Fin (Module.finrank ℝ V), u ≠ v →
      c u v • (ExteriorAlgebra.ι ℝ (e u) * ExteriorAlgebra.ι ℝ (e v)) =
        e.ExteriorAlgebra.repr ω {u, v} • e.ExteriorAlgebra {u, v} := by
    intro u v huv
    rcases lt_or_gt_of_ne huv with h | h
    · simp [hc_def, h, basis_exteriorAlgebra_pair e h]
    · simp only [hc_def, h, not_lt_of_gt h, ↓reduceIte]
      rw [ext_swap (e u) (e v), smul_neg, neg_smul, neg_neg, ← basis_exteriorAlgebra_pair e h,
        Finset.pair_comm]
  have hωS_eq : ωS = ∑ s ∈ Finset.univ.filter (fun s : Set.powersetCard (Fin (Module.finrank ℝ V)) 2 => s.1 ⊆ S),
      e.ExteriorAlgebra.repr ω s.1 • e.ExteriorAlgebra s.1 := by
    let p1 : Set.powersetCard (Fin (Module.finrank ℝ V)) 2 := ⟨{a, b}, Finset.card_pair (ne_of_lt hab)⟩
    let p2 : Set.powersetCard (Fin (Module.finrank ℝ V)) 2 := ⟨{a, p}, Finset.card_pair (Ne.symm hpa)⟩
    let p3 : Set.powersetCard (Fin (Module.finrank ℝ V)) 2 := ⟨{a, q}, Finset.card_pair (Ne.symm hqa)⟩
    let p4 : Set.powersetCard (Fin (Module.finrank ℝ V)) 2 := ⟨{b, p}, Finset.card_pair (Ne.symm hpb)⟩
    let p5 : Set.powersetCard (Fin (Module.finrank ℝ V)) 2 := ⟨{b, q}, Finset.card_pair (Ne.symm hqb)⟩
    let p6 : Set.powersetCard (Fin (Module.finrank ℝ V)) 2 := ⟨{p, q}, Finset.card_pair hpq⟩
    have hfilt : Finset.univ.filter (fun s : Set.powersetCard (Fin (Module.finrank ℝ V)) 2 => s.1 ⊆ S) =
        {p1, p2, p3, p4, p5, p6} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff]
      constructor
      · intro hs
        obtain ⟨u, v, huv, hsuv⟩ := Finset.card_eq_two.1 s.2
        have hu : u ∈ S := hs (by rw [hsuv]; simp)
        have hv : v ∈ S := hs (by rw [hsuv]; simp)
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;>
          subst hu <;> subst hv
        all_goals first
          | exact absurd rfl huv
          | (rw [hsuv]; simp [p1, p2, p3, p4, p5, p6, Finset.pair_comm])
      · intro hs
        rcases hs with h | h | h | h | h | h <;> rw [h] <;>
          intro x hx <;> simp only [p1, p2, p3, p4, p5, p6, S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢ <;> tauto
    have hne_pair : ∀ x₁ y₁ x₂ y₂ : Fin (Module.finrank ℝ V),
        ({x₁, y₁} : Finset _) = {x₂, y₂} → (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
      intro x₁ y₁ x₂ y₂ h
      have h1 : x₁ ∈ ({x₂, y₂} : Finset _) := by rw [← h]; simp
      have h2 : y₁ ∈ ({x₂, y₂} : Finset _) := by rw [← h]; simp
      have h3 : x₂ ∈ ({x₁, y₁} : Finset _) := by rw [h]; simp
      have h4 : y₂ ∈ ({x₁, y₁} : Finset _) := by rw [h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
      tauto
    have hne12 : p1 ≠ p2 := fun h => by rcases hne_pair _ _ _ _ (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hpb h2.symm; exact hpa h1.symm]
    have hne13 : p1 ≠ p3 := fun h => by rcases hne_pair _ _ _ _ (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hqb h2.symm; exact hqa h1.symm]
    have hne14 : p1 ≠ p4 := fun h => by rcases hne_pair _ _ _ _ (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact (ne_of_lt hab) h1; exact hpa h1.symm]
    have hne15 : p1 ≠ p5 := fun h => by rcases hne_pair _ _ _ _ (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact (ne_of_lt hab) h1; exact hqa h1.symm]
    have hne16 : p1 ≠ p6 := fun h => by rcases hne_pair _ _ _ _ (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hpa h1.symm; exact hqa h1.symm]
    have hne23 : p2 ≠ p3 := fun h => by rcases hne_pair _ _ _ _ (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hpq h2; exact hqa h1.symm]
    have hne24 : p2 ≠ p4 := fun h => by rcases hne_pair _ _ _ _ (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact (ne_of_lt hab) h1; exact hpa h1.symm]
    have hne25 : p2 ≠ p5 := fun h => by rcases hne_pair _ _ _ _ (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact (ne_of_lt hab) h1; exact hqa h1.symm]
    have hne26 : p2 ≠ p6 := fun h => by rcases hne_pair _ _ _ _ (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hpa h1.symm; exact hqa h1.symm]
    have hne34 : p3 ≠ p4 := fun h => by rcases hne_pair _ _ _ _ (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact (ne_of_lt hab) h1; exact hpa h1.symm]
    have hne35 : p3 ≠ p5 := fun h => by rcases hne_pair _ _ _ _ (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact (ne_of_lt hab) h1; exact hqa h1.symm]
    have hne36 : p3 ≠ p6 := fun h => by rcases hne_pair _ _ _ _ (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hpa h1.symm; exact hqa h1.symm]
    have hne45 : p4 ≠ p5 := fun h => by rcases hne_pair _ _ _ _ (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hpq h2; exact hqb h1.symm]
    have hne46 : p4 ≠ p6 := fun h => by rcases hne_pair _ _ _ _ (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hpb h1.symm; exact hqb h1.symm]
    have hne56 : p5 ≠ p6 := fun h => by rcases hne_pair _ _ _ _ (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hpb h1.symm; exact hqb h1.symm]
    rw [hfilt]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      not_or, hne12, hne13, hne14, hne15, hne16, hne23, hne24, hne25, hne26, hne34, hne35, hne36,
      hne45, hne46, hne56, not_false_eq_true, and_self, ωS]
    rw [hpair_eq a b (ne_of_lt hab), hpair_eq a p (Ne.symm hpa), hpair_eq a q (Ne.symm hqa),
      hpair_eq b p (Ne.symm hpb), hpair_eq b q (Ne.symm hqb), hpair_eq p q hpq]
    simp only [p1, p2, p3, p4, p5, p6]
    abel
  let T1 := Finset.univ.filter (fun s : Set.powersetCard (Fin (Module.finrank ℝ V)) 2 => s.1 ⊆ S)
  let T2 := Finset.univ.filter (fun s : Set.powersetCard (Fin (Module.finrank ℝ V)) 2 => ¬s.1 ⊆ S)
  let ωR : ExteriorAlgebra ℝ V := ∑ s ∈ T2, e.ExteriorAlgebra.repr ω s.1 • e.ExteriorAlgebra s.1
  have hsplit : ω = ωS + ωR := by
    rw [hωS_eq]
    exact hω_sum_pairs.trans (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : Set.powersetCard (Fin (Module.finrank ℝ V)) 2 => s.1 ⊆ S)
      (fun s => e.ExteriorAlgebra.repr ω s.1 • e.ExteriorAlgebra s.1)).symm
  have hrepr_eq : e.ExteriorAlgebra.repr (ω * ω) S = e.ExteriorAlgebra.repr (ωS * ωS) S := by
    have hprod : ω * ω = ωS * ωS + ωS * ωR + (ωR * ωS + ωR * ωR) := by
      have hp : ∀ x y : ExteriorAlgebra ℝ V, (x + y) * (x + y) = x * x + x * y + (y * x + y * y) :=
        fun x y => by rw [add_mul, mul_add, mul_add, add_assoc]
      rw [hsplit, hp]
    have h1 : e.ExteriorAlgebra.repr (ωS * ωR) S = 0 := by
      rw [hωS_eq]
      exact repr_sum_mul_sum_eq_zero e S (fun s => e.ExteriorAlgebra.repr ω s.1) T1 T2
        (fun _ _ t ht h => (Finset.mem_filter.1 ht).2 h.2)
    have h2 : e.ExteriorAlgebra.repr (ωR * ωS) S = 0 := by
      rw [hωS_eq]
      exact repr_sum_mul_sum_eq_zero e S (fun s => e.ExteriorAlgebra.repr ω s.1) T2 T1
        (fun s hs _ _ h => (Finset.mem_filter.1 hs).2 h.1)
    have h3 : e.ExteriorAlgebra.repr (ωR * ωR) S = 0 :=
      repr_sum_mul_sum_eq_zero e S (fun s => e.ExteriorAlgebra.repr ω s.1) T2 T2
        (fun s hs _ _ h => (Finset.mem_filter.1 hs).2 h.1)
    rw [hprod, map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      h1, h2, h3, add_zero, add_zero, add_zero]
  have hωS_sq : ωS * ωS = (2 * (c a b * c p q - c a p * c b q + c a q * c b p)) •
      (ExteriorAlgebra.ι ℝ (e a) * ExteriorAlgebra.ι ℝ (e b) *
        ExteriorAlgebra.ι ℝ (e p) * ExteriorAlgebra.ι ℝ (e q)) :=
    six_bivector_sq (e a) (e b) (e p) (e q) (c a b) (c a p) (c a q) (c b p) (c b q) (c p q)
  rw [hrepr_eq, hωS_sq, map_smul, Finsupp.smul_apply, smul_eq_mul] at hrepr0
  have hnz : e.ExteriorAlgebra.repr
      (ExteriorAlgebra.ι ℝ (e a) * ExteriorAlgebra.ι ℝ (e b) *
        ExteriorAlgebra.ι ℝ (e p) * ExteriorAlgebra.ι ℝ (e q)) S ≠ 0 :=
    basis_exteriorAlgebra_four_ne_zero e (ne_of_lt hab) (Ne.symm hpa) (Ne.symm hqa)
      (Ne.symm hpb) (Ne.symm hqb) hpq
  have hpl : 2 * (c a b * c p q - c a p * c b q + c a q * c b p) = 0 :=
    (mul_eq_zero.1 hrepr0).resolve_right hnz
  have h1 := hc_skew p b
  have h2 := hc_skew q b
  rw [h1, h2] at hpl
  linarith
lemma simple_of_wedge_self_eq_zero
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ω : ExteriorAlgebra ℝ V}
    (hω2 : ω ∈ ExteriorAlgebra.exteriorPower ℝ 2 V)
    (hne : ω ≠ 0) (hsq : ω * ω = 0) :
    ∃ u v : V, ω = ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v := by
  let e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V := Module.finBasis ℝ V
  let c : Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ := fun p q =>
    if p < q then e.ExteriorAlgebra.repr ω {p, q}
    else if q < p then -(e.ExteriorAlgebra.repr ω {q, p})
    else 0
  have hc_skew : ∀ p q, c q p = -(c p q) := by
    intro p q
    simp only [c]
    rcases lt_trichotomy p q with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp
    · simp [h, not_lt_of_gt h]
  have hc_self : ∀ p, c p p = 0 := fun p => by simp [c]
  have hω_sum_pairs : ω = ∑ s : Set.powersetCard (Fin (Module.finrank ℝ V)) 2,
      e.ExteriorAlgebra.repr ω s.1 • e.ExteriorAlgebra s.1 := by
    let b2 := e.exteriorPower 2
    have h1 := b2.sum_repr ⟨ω, hω2⟩
    have h2 := congrArg (Subtype.val : ExteriorAlgebra.exteriorPower ℝ 2 V → ExteriorAlgebra ℝ V) h1
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h2
    have h3 : ∀ s : Set.powersetCard (Fin (Module.finrank ℝ V)) 2,
        b2.repr ⟨ω, hω2⟩ s = e.ExteriorAlgebra.repr ω s.1 := by
      intro s
      have h4 := congrArg (fun z => e.ExteriorAlgebra.repr z s.1) h2
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply] at h4
      rw [← h4]
      rw [Finset.sum_eq_single s]
      · rw [show (b2 s : ExteriorAlgebra ℝ V) = e.ExteriorAlgebra s.1 from
          (ExteriorAlgebra.basis_eq_coe_basis e s).symm,
          e.ExteriorAlgebra.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro t _ hts
        rw [show (b2 t : ExteriorAlgebra ℝ V) = e.ExteriorAlgebra t.1 from
          (ExteriorAlgebra.basis_eq_coe_basis e t).symm,
          e.ExteriorAlgebra.repr_self, Finsupp.single_eq_of_ne (Subtype.coe_ne_coe.2 hts.symm), smul_zero]
      · intro h; exact absurd (Finset.mem_univ s) h
    conv_lhs => rw [← h2]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h3 s, ExteriorAlgebra.basis_eq_coe_basis e s]
  have hω_double : (2 : ℝ) • ω =
      ∑ p : Fin (Module.finrank ℝ V), ∑ q : Fin (Module.finrank ℝ V),
        c p q • (ExteriorAlgebra.ι ℝ (e p) * ExteriorAlgebra.ι ℝ (e q)) := by
    have hterm : ∀ p q : Fin (Module.finrank ℝ V),
        c p q • (ExteriorAlgebra.ι ℝ (e p) * ExteriorAlgebra.ι ℝ (e q)) =
          (if p < q then e.ExteriorAlgebra.repr ω {p, q} • e.ExteriorAlgebra {p, q} else 0) +
          (if q < p then e.ExteriorAlgebra.repr ω {q, p} • e.ExteriorAlgebra {q, p} else 0) := by
      intro p q
      rcases lt_trichotomy p q with h | rfl | h
      · simp [c, h, not_lt_of_gt h, basis_exteriorAlgebra_pair e h]
      · simp [c]
      · simp only [c, h, not_lt_of_gt h, ↓reduceIte, zero_add]
        rw [ext_swap (e p) (e q), smul_neg, neg_smul, neg_neg, basis_exteriorAlgebra_pair e h]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hpart : (∑ p : Fin (Module.finrank ℝ V), ∑ q : Fin (Module.finrank ℝ V),
        if p < q then e.ExteriorAlgebra.repr ω {p, q} • e.ExteriorAlgebra {p, q} else 0) = ω := by
      conv_rhs => rw [hω_sum_pairs]
      rw [← Finset.sum_product']
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun pq hpq => ⟨{pq.1, pq.2}, Finset.card_pair (ne_of_lt (Finset.mem_filter.1 hpq).2)⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        have hlt₁ : a₁ < b₁ := (Finset.mem_filter.1 h₁).2
        have hlt₂ : a₂ < b₂ := (Finset.mem_filter.1 h₂).2
        have hset : ({a₁, b₁} : Finset _) = {a₂, b₂} := congrArg Subtype.val heq
        have ha₁ : a₁ ∈ ({a₂, b₂} : Finset _) := by rw [← hset]; simp
        have hb₁ : b₁ ∈ ({a₂, b₂} : Finset _) := by rw [← hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
        rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
        · exact absurd hlt₁ (lt_irrefl _)
        · rfl
        · exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
        · exact absurd hlt₁ (lt_irrefl _)
      · intro s _
        obtain ⟨u, v, huv, hs⟩ := Finset.card_eq_two.1 s.2
        rcases lt_or_gt_of_ne huv with h | h
        · exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩,
            Subtype.ext (by simp [hs])⟩
        · exact ⟨(v, u), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩,
            Subtype.ext (by simp [hs, Finset.pair_comm])⟩
    have hpart2 : (∑ p : Fin (Module.finrank ℝ V), ∑ q : Fin (Module.finrank ℝ V),
        if q < p then e.ExteriorAlgebra.repr ω {q, p} • e.ExteriorAlgebra {q, p} else 0) = ω := by
      rw [Finset.sum_comm]; exact hpart
    rw [hpart, hpart2, two_smul]
  have hex : ∃ a b : Fin (Module.finrank ℝ V), a < b ∧ c a b ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    have h20 : (2 : ℝ) • ω = 0 := by
      rw [hω_double]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      have hc0 : c p q = 0 := by
        rcases lt_trichotomy p q with h | rfl | h
        · exact hall p q h
        · exact hc_self p
        · rw [hc_skew q p, hall q p h, neg_zero]
      rw [hc0, zero_smul]
    exact (smul_eq_zero.1 h20).resolve_left (by norm_num)
  obtain ⟨a, b, hab, hcab⟩ := hex
  have hplucker : ∀ p q : Fin (Module.finrank ℝ V),
      c p b * c a q - c q b * c a p = c a b * c p q :=
    plucker_rel_of_wedge_sq_zero hsq e c (fun _ _ => rfl) hc_skew hc_self hω_sum_pairs hab
  let u : V := ∑ p : Fin (Module.finrank ℝ V), c p b • e p
  let v : V := (c a b)⁻¹ • ∑ q : Fin (Module.finrank ℝ V), c a q • e q
  refine ⟨u, v, ?_⟩
  have huv : (2 : ℝ) • (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v) = (2 : ℝ) • ω := by
    rw [hω_double]
    have hcalc : ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v =
        (c a b)⁻¹ • ∑ p : Fin (Module.finrank ℝ V), ∑ q : Fin (Module.finrank ℝ V),
          (c p b * c a q) • (ExteriorAlgebra.ι ℝ (e p) * ExteriorAlgebra.ι ℝ (e q)) := by
      simp only [u, v, map_smul, map_sum, mul_smul_comm, Finset.sum_mul, Finset.mul_sum,
        smul_mul_assoc]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_smul, mul_comm]
    have hcalc_swap : ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v =
        (c a b)⁻¹ • ∑ p : Fin (Module.finrank ℝ V), ∑ q : Fin (Module.finrank ℝ V),
          (-(c q b * c a p)) • (ExteriorAlgebra.ι ℝ (e p) * ExteriorAlgebra.ι ℝ (e q)) := by
      rw [hcalc, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [ext_swap (e q) (e p), smul_neg, neg_smul]
    calc (2 : ℝ) • (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v)
        = ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v + ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v :=
          two_smul _ _
      _ = (c a b)⁻¹ • (∑ p, ∑ q, (c p b * c a q) • (ExteriorAlgebra.ι ℝ (e p) * ExteriorAlgebra.ι ℝ (e q)) +
            ∑ p, ∑ q, (-(c q b * c a p)) • (ExteriorAlgebra.ι ℝ (e p) * ExteriorAlgebra.ι ℝ (e q))) := by
          rw [congr_arg₂ (· + ·) hcalc hcalc_swap, ← smul_add]
      _ = (c a b)⁻¹ • ∑ p, ∑ q, (c a b * c p q) • (ExteriorAlgebra.ι ℝ (e p) * ExteriorAlgebra.ι ℝ (e q)) := by
          congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← add_smul, ← sub_eq_add_neg, hplucker p q]
      _ = ∑ p, ∑ q, c p q • (ExteriorAlgebra.ι ℝ (e p) * ExteriorAlgebra.ι ℝ (e q)) := by
          simp only [Finset.smul_sum, smul_smul, inv_mul_cancel_left₀ hcab]
  exact ((smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0)) huv).symm

-- Part 5B: Intersecting 2-planes & Star Case

private lemma linearIndependent_pair_of_wedge_ne_zero
    {V : Type} [AddCommGroup V] [Module ℝ V] {u v : V}
    (h : ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
  have hg0 : g 0 = 0 := by
    by_contra h0
    have hu : u = (-(g 0)⁻¹ * g 1) • v := by
      have h1 : g 0 • u = -(g 1 • v) := eq_neg_of_add_eq_zero_left hg
      calc u = (g 0)⁻¹ • (g 0 • u) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
        _ = (g 0)⁻¹ • (-(g 1 • v)) := by rw [h1]
        _ = (-(g 0)⁻¹ * g 1) • v := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
    apply h
    rw [hu, map_smul, smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero]
  have hg1 : g 1 = 0 := by
    by_contra h1
    rw [hg0, zero_smul, zero_add] at hg
    have hv : v = 0 := (smul_eq_zero.1 hg).resolve_left h1
    apply h
    rw [hv, map_zero, mul_zero]
  fin_cases i <;> assumption

private lemma intersect_of_wedge_eq_zero
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {u₁ v₁ u₂ v₂ : V}
    (h1 : ExteriorAlgebra.ι ℝ u₁ * ExteriorAlgebra.ι ℝ v₁ ≠ 0)
    (h2 : ExteriorAlgebra.ι ℝ u₂ * ExteriorAlgebra.ι ℝ v₂ ≠ 0)
    (h0 : (ExteriorAlgebra.ι ℝ u₁ * ExteriorAlgebra.ι ℝ v₁) *
      (ExteriorAlgebra.ι ℝ u₂ * ExteriorAlgebra.ι ℝ v₂) = 0) :
    Submodule.span ℝ {u₁, v₁} ⊓ Submodule.span ℝ {u₂, v₂} ≠ ⊥ := by
  intro hbot
  have hli1 := linearIndependent_pair_of_wedge_ne_zero h1
  have hli2 := linearIndependent_pair_of_wedge_ne_zero h2
  have hli4 : LinearIndependent ℝ ![u₁, v₁, u₂, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hg
    have hmem1 : g 0 • u₁ + g 1 • v₁ ∈ Submodule.span ℝ {u₁, v₁} :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hmem2 : -(g 2 • u₂ + g 3 • v₂) ∈ Submodule.span ℝ {u₂, v₂} :=
      Submodule.neg_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    have heq : g 0 • u₁ + g 1 • v₁ = -(g 2 • u₂ + g 3 • v₂) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← hg]; abel
    have hboth : g 0 • u₁ + g 1 • v₁ ∈ Submodule.span ℝ {u₁, v₁} ⊓ Submodule.span ℝ {u₂, v₂} :=
      ⟨hmem1, heq ▸ hmem2⟩
    rw [hbot, Submodule.mem_bot] at hboth
    have hboth2 : g 2 • u₂ + g 3 • v₂ = 0 := by
      rw [hboth] at heq; exact neg_eq_zero.1 heq.symm
    have hg01 : ∀ j : Fin 2, ![g 0, g 1] j = 0 :=
      Fintype.linearIndependent_iff.1 hli1 ![g 0, g 1] (by simpa [Fin.sum_univ_two] using hboth)
    have hg23 : ∀ j : Fin 2, ![g 2, g 3] j = 0 :=
      Fintype.linearIndependent_iff.1 hli2 ![g 2, g 3] (by simpa [Fin.sum_univ_two] using hboth2)
    fin_cases i
    · exact hg01 0
    · exact hg01 1
    · exact hg23 0
    · exact hg23 1
  -- Extend ![u₁, v₁, u₂, v₂] to a basis of V
  let f : Fin 4 → V := ![u₁, v₁, u₂, v₂]
  have hli_range : LinearIndepOn ℝ id (Set.range f) := by
    rw [LinearIndepOn]
    convert hli4.comp (Equiv.ofInjective f hli4.injective).symm (Equiv.injective _)
    rename_i x
    rcases x with ⟨x, i, rfl⟩
    simp [f]
  let b_ext := Module.Basis.extend hli_range
  have hfin_ext := Module.Finite.finite_basis b_ext
  letI := @Fintype.ofFinite _ hfin_ext
  have hcard_idx := (Module.finrank_eq_card_basis b_ext).symm
  let eqv := Fintype.equivFinOfCardEq hcard_idx
  let e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V := b_ext.reindex eqv
  have hmem_ext : ∀ j : Fin 4, f j ∈ _ :=
    fun j => LinearIndepOn.subset_extend hli_range (Set.subset_univ (Set.range f)) ⟨j, rfl⟩
  let idx : Fin 4 → Fin (Module.finrank ℝ V) := fun j => eqv ⟨f j, hmem_ext j⟩
  have he_idx : ∀ j : Fin 4, e (idx j) = f j := by
    intro j
    simp [e, idx, b_ext, Module.Basis.extend_apply_self]
  have hidx_inj : Function.Injective idx := by
    intro j₁ j₂ heq
    have h1 := eqv.injective heq
    have h2 : f j₁ = f j₂ := congrArg Subtype.val h1
    exact hli4.injective h2
  have hnz := basis_exteriorAlgebra_four_ne_zero e
    (hidx_inj.ne (by decide : (0 : Fin 4) ≠ 1)) (hidx_inj.ne (by decide : (0 : Fin 4) ≠ 2))
    (hidx_inj.ne (by decide : (0 : Fin 4) ≠ 3)) (hidx_inj.ne (by decide : (1 : Fin 4) ≠ 2))
    (hidx_inj.ne (by decide : (1 : Fin 4) ≠ 3)) (hidx_inj.ne (by decide : (2 : Fin 4) ≠ 3))
  rw [he_idx 0, he_idx 1, he_idx 2, he_idx 3] at hnz
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hnz
  rw [show ExteriorAlgebra.ι ℝ u₁ * ExteriorAlgebra.ι ℝ v₁ * ExteriorAlgebra.ι ℝ u₂ * ExteriorAlgebra.ι ℝ v₂ =
      (ExteriorAlgebra.ι ℝ u₁ * ExteriorAlgebra.ι ℝ v₁) *
        (ExteriorAlgebra.ι ℝ u₂ * ExteriorAlgebra.ι ℝ v₂) by simp only [mul_assoc],
    h0, map_zero, Finsupp.zero_apply] at hnz
  exact hnz rfl

private lemma one_ne_zero_clifford
    {V : Type} [AddCommGroup V] [Module ℝ V] (q : QuadraticForm ℝ V) :
    (1 : CliffordAlgebra q) ≠ 0 := by
  intro h
  have h1 : CliffordAlgebra.equivExterior q (1 : CliffordAlgebra q) = 0 := by rw [h, map_zero]
  have h2 : (1 : ExteriorAlgebra ℝ V) = 0 := by simpa [CliffordAlgebra.equivExterior] using h1
  have h3 := congrArg (ExteriorAlgebra.algebraMapInv (R := ℝ) (M := V)) h2
  simp at h3

private lemma linearIndependent_B
    {V : Type} [AddCommGroup V] [Module ℝ V] (q : QuadraticForm ℝ V)
    {k : ℕ} (B : Fin k → CliffordAlgebra q)
    (hsq : ∀ i, B i ^ 2 = -1)
    (hanti : ∀ i j, i ≠ j → B i * B j = -(B j * B i)) :
    LinearIndependent ℝ B := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsq0 : (∑ i : Fin k, c i • B i) * (∑ j : Fin k, c j • B j) = 0 := by
    rw [hc, zero_mul]
  have hexpand : (∑ i : Fin k, c i • B i) * (∑ j : Fin k, c j • B j) =
      (-(∑ i : Fin k, c i ^ 2)) • (1 : CliffordAlgebra q) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hdiag : ∀ i : Fin k,
        (∑ j : Fin k, (c i * c j) • (B i * B j)) =
          (-(c i ^ 2)) • (1 : CliffordAlgebra q) +
            ∑ j ∈ Finset.univ.erase i, (c i * c j) • (B i * B j) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      rw [← pow_two, ← pow_two, hsq i, smul_neg, neg_smul]
    simp_rw [hdiag, Finset.sum_add_distrib]
    have hoff : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (c i * c j) • (B i * B j)) = 0 := by
      have h2 : (2 : ℝ) • (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (c i * c j) • (B i * B j)) = 0 := by
        rw [two_smul]
        have hswap : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (c i * c j) • (B i * B j)) =
            ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, -((c i * c j) • (B i * B j)) := by
          have h1 : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (c i * c j) • (B i * B j)) =
              ∑ i : Fin k, ∑ j : Fin k, if j ≠ i then (c i * c j) • (B i * B j) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter, Finset.filter_ne']
          have h2' : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, -((c i * c j) • (B i * B j))) =
              ∑ i : Fin k, ∑ j : Fin k, if j ≠ i then -((c i * c j) • (B i * B j)) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter, Finset.filter_ne']
          rw [h1, h2', Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : j = i
          · simp [hij]
          · simp only [hij, Ne.symm hij, ite_true, ne_eq, not_false_eq_true]
            rw [mul_comm (c j) (c i), hanti j i hij, smul_neg]
        conv_lhs => arg 2; rw [hswap]
        simp [Finset.sum_neg_distrib]
      exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
    rw [hoff, add_zero, ← Finset.sum_smul, Finset.sum_neg_distrib]
  rw [hexpand] at hsq0
  have hsum0 : -(∑ i : Fin k, c i ^ 2) = 0 :=
    (smul_eq_zero.1 hsq0).resolve_right (one_ne_zero_clifford q)
  have hsum0' : ∑ i : Fin k, c i ^ 2 = 0 := neg_eq_zero.1 hsum0
  intro i
  have hci2 : c i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j))).1 hsum0' i (Finset.mem_univ i)
  exact sq_eq_zero_iff.1 hci2

private lemma wedge_prop_of_same_plane
    {V : Type} [AddCommGroup V] [Module ℝ V]
    {u₁ v₁ u₂ v₂ : V}
    (hu₂ : u₂ ∈ Submodule.span ℝ {u₁, v₁})
    (hv₂ : v₂ ∈ Submodule.span ℝ {u₁, v₁}) :
    ∃ r : ℝ, ExteriorAlgebra.ι ℝ u₂ * ExteriorAlgebra.ι ℝ v₂ =
      r • (ExteriorAlgebra.ι ℝ u₁ * ExteriorAlgebra.ι ℝ v₁) := by
  rw [Submodule.mem_span_pair] at hu₂ hv₂
  obtain ⟨a, b, rfl⟩ := hu₂
  obtain ⟨c, d, rfl⟩ := hv₂
  refine ⟨a * d - b * c, ?_⟩
  simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    ExteriorAlgebra.ι_sq_zero, smul_zero, zero_add, add_zero, ext_swap v₁ u₁, smul_neg, smul_smul,
    sub_smul]
  rw [mul_comm d a, mul_comm c b]
  abel

private lemma star_of_four_le
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (q : QuadraticForm ℝ V) {k : ℕ} (hk : 4 ≤ k)
    (B : Fin k → CliffordAlgebra q)
    (hb : ∀ i, CliffordAlgebra.equivExterior q (B i) ∈ ExteriorAlgebra.exteriorPower ℝ 2 V)
    (hsq : ∀ i, B i ^ 2 = -1)
    (hanti : ∀ i j, i ≠ j → B i * B j = -(B j * B i)) :
    ∃ (e₀ : V) (w : Fin k → V),
      q e₀ ≠ 0 ∧
      (∀ i, QuadraticMap.associated (R := ℝ) q e₀ (w i) = 0) ∧
      (∀ i j, i ≠ j → QuadraticMap.associated (R := ℝ) q (w i) (w j) = 0) ∧
      (∀ i, B i = CliffordAlgebra.ι q e₀ * CliffordAlgebra.ι q (w i)) := by
  have hω_ne : ∀ i : Fin k, CliffordAlgebra.equivExterior q (B i) ≠ 0 := by
    intro i h0
    have hBi : B i = 0 := (CliffordAlgebra.equivExterior q).injective (by rw [h0, map_zero])
    have h1 : (0 : CliffordAlgebra q) = -1 := by simpa [hBi] using hsq i
    exact one_ne_zero_clifford q (neg_eq_zero.1 h1.symm)
  have hsimple : ∀ i : Fin k, ∃ u v : V,
      CliffordAlgebra.equivExterior q (B i) = ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v :=
    fun i => simple_of_wedge_self_eq_zero (hb i) (hω_ne i)
      (bivector_wedge_self_eq_zero q (hb i) (hsq i))
  choose u v huv using hsimple
  let P : Fin k → Submodule ℝ V := fun i => Submodule.span ℝ {u i, v i}
  have hli_uv : ∀ i, LinearIndependent ℝ ![u i, v i] := fun i =>
    linearIndependent_pair_of_wedge_ne_zero (huv i ▸ hω_ne i)
  have hfin_P : ∀ i, Module.finrank ℝ (P i) = 2 := by
    intro i
    have hspan : Submodule.span ℝ (Set.range ![u i, v i]) = P i := by
      congr 1; ext x; simp [Fin.exists_fin_two, or_comm]
    rw [← hspan, finrank_span_eq_card (hli_uv i), Fintype.card_fin]
  have hP_ne : ∀ i j : Fin k, i ≠ j → P i ≠ P j := by
    intro i j hij heq
    have hu : u j ∈ P i := heq ▸ Submodule.subset_span (by simp)
    have hv : v j ∈ P i := heq ▸ Submodule.subset_span (by simp)
    obtain ⟨r, hr⟩ := wedge_prop_of_same_plane hu hv
    rw [← huv i, ← huv j] at hr
    have hBj : B j = r • B i :=
      (CliffordAlgebra.equivExterior q).injective (by rw [map_smul, hr])
    have hcomm : B i * B j = B j * B i := by
      rw [hBj, mul_smul_comm, smul_mul_assoc]
    have hzero : B i * B j = 0 := by
      have h1 := hanti i j hij
      rw [← hcomm] at h1
      have h2 : (2 : ℝ) • (B i * B j) = 0 := by
        rw [two_smul]
        calc B i * B j + B i * B j = B i * B j + -(B i * B j) := congr_arg (B i * B j + ·) h1
          _ = 0 := add_neg_cancel _
      exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
    have hneg1 : B i * (B i * B j) = -B j := by
      rw [← mul_assoc, ← pow_two, hsq i, neg_one_mul]
    rw [hzero, mul_zero] at hneg1
    have hBj0 : B j = 0 := neg_eq_zero.1 hneg1.symm
    exact hω_ne j (by rw [hBj0, map_zero])
  have hP_inf_ne : ∀ i j : Fin k, i ≠ j → P i ⊓ P j ≠ ⊥ := by
    intro i j hij
    have hw0 := bivector_wedge_eq_zero q (hb i) (hb j) (hanti i j hij)
    rw [huv i, huv j] at hw0
    exact intersect_of_wedge_eq_zero (huv i ▸ hω_ne i) (huv j ▸ hω_ne j) hw0
  have hP_inf_dim : ∀ i j : Fin k, i ≠ j → Module.finrank ℝ (P i ⊓ P j : Submodule ℝ V) = 1 := by
    intro i j hij
    have hpos : 0 < Module.finrank ℝ (P i ⊓ P j : Submodule ℝ V) := by
      obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hP_inf_ne i j hij)
      exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨x, hx⟩, by simpa⟩
    have hle : Module.finrank ℝ (P i ⊓ P j : Submodule ℝ V) ≤ 2 := by
      rw [← hfin_P i]; exact Submodule.finrank_mono inf_le_left
    have hne2 : Module.finrank ℝ (P i ⊓ P j : Submodule ℝ V) ≠ 2 := by
      intro h2
      have h1 : P i ⊓ P j = P i :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h2, hfin_P i])
      have h2' : P i ⊓ P j = P j :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [h2, hfin_P j])
      exact hP_ne i j hij (h1.symm.trans h2')
    omega
  -- Prove ∃ e₀ ≠ 0, ∀ i, e₀ ∈ P i
  have hstar : ∃ e₀ : V, e₀ ≠ 0 ∧ ∀ i : Fin k, e₀ ∈ P i := by
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    obtain ⟨e₀, he₀_mem, he₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hP_inf_ne i0 i1 hi01)
    by_cases hall : ∀ i : Fin k, e₀ ∈ P i
    · exact ⟨e₀, he₀_ne, hall⟩
    · exfalso
      push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hji0 : j ≠ i0 := fun h => hj (h ▸ he₀_mem.1)
      have hji1 : j ≠ i1 := fun h => hj (h ▸ he₀_mem.2)
      let W : Submodule ℝ V := P i0 ⊔ P i1
      have hfinW : Module.finrank ℝ W = 3 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq (P i0) (P i1)
        rw [hfin_P i0, hfin_P i1, hP_inf_dim i0 i1 hi01] at h
        change Module.finrank ℝ (P i0 ⊔ P i1 : Submodule ℝ V) = 3
        omega
      have hinf01 : P i0 ⊓ P i1 = Submodule.span ℝ {e₀} := by
        have hle : Submodule.span ℝ {e₀} ≤ P i0 ⊓ P i1 :=
          Submodule.span_le.2 (Set.singleton_subset_iff.2 he₀_mem)
        have h1 : Module.finrank ℝ (Submodule.span ℝ {e₀}) = 1 :=
          finrank_span_singleton he₀_ne
        exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [h1, hP_inf_dim i0 i1 hi01])).symm
      have hPjW : P j ≤ W := by
        obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hP_inf_ne j i0 hji0)
        obtain ⟨b, hb_mem, hb_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hP_inf_ne j i1 hji1)
        have hli_ab : LinearIndependent ℝ ![a, b] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg r
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one] at hg
          have hg0 : g 0 = 0 := by
            by_contra h0
            have ha1 : a ∈ P i1 := by
              have h1 : a = (-(g 0)⁻¹ * g 1) • b := by
                have h2 : g 0 • a = -(g 1 • b) := eq_neg_of_add_eq_zero_left hg
                calc a = (g 0)⁻¹ • (g 0 • a) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
                  _ = (-(g 0)⁻¹ * g 1) • b := by rw [h2, smul_neg, smul_smul, neg_mul, neg_smul]
              rw [h1]; exact Submodule.smul_mem _ _ hb_mem.2
            have ha01 : a ∈ P i0 ⊓ P i1 := ⟨ha_mem.2, ha1⟩
            rw [hinf01, Submodule.mem_span_singleton] at ha01
            obtain ⟨t, ht⟩ := ha01
            have ht0 : t ≠ 0 := fun h => ha_ne (by rw [← ht, h, zero_smul])
            have he₀j : e₀ ∈ P j := by
              have : e₀ = t⁻¹ • a := by rw [← ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
              rw [this]; exact Submodule.smul_mem _ _ ha_mem.1
            exact hj he₀j
          have hg1 : g 1 = 0 := by
            rw [hg0, zero_smul, zero_add] at hg
            exact (smul_eq_zero.1 hg).resolve_right hb_ne
          fin_cases r <;> assumption
        have hspan_le : Submodule.span ℝ {a, b} ≤ P j :=
          Submodule.span_le.2 (by intro x hx; rcases hx with rfl | rfl <;> [exact ha_mem.1; exact hb_mem.1])
        have hspan_dim : Module.finrank ℝ (Submodule.span ℝ {a, b}) = 2 := by
          have hs : Submodule.span ℝ (Set.range ![a, b]) = Submodule.span ℝ {a, b} := by
            congr 1; ext x; simp [Fin.exists_fin_two, or_comm]
          rw [← hs, finrank_span_eq_card hli_ab, Fintype.card_fin]
        have hPj_eq : Submodule.span ℝ {a, b} = P j :=
          Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hspan_dim, hfin_P j])
        rw [← hPj_eq]
        exact Submodule.span_le.2 (by
          intro x hx
          rcases hx with rfl | rfl
          · exact Submodule.mem_sup_left ha_mem.2
          · exact Submodule.mem_sup_right hb_mem.2)
      -- Every P m ≤ W!
      have hallW : ∀ m : Fin k, P m ≤ W := by
        intro m
        by_cases hm0 : m = i0
        · rw [hm0]; exact le_sup_left
        by_cases hm1 : m = i1
        · rw [hm1]; exact le_sup_right
        by_cases hmj : m = j
        · rw [hmj]; exact hPjW
        obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hP_inf_ne m i0 hm0)
        obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hP_inf_ne m i1 hm1)
        obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hP_inf_ne m j hmj)
        have hnot_all_col : ¬(y ∈ Submodule.span ℝ {x} ∧ z ∈ Submodule.span ℝ {x}) := by
          rintro ⟨hyx, hzx⟩
          rw [Submodule.mem_span_singleton] at hyx hzx
          obtain ⟨ry, hry⟩ := hyx
          obtain ⟨rz, hrz⟩ := hzx
          have hry0 : ry ≠ 0 := fun h => hy_ne (by rw [← hry, h, zero_smul])
          have hrz0 : rz ≠ 0 := fun h => hz_ne (by rw [← hrz, h, zero_smul])
          have hx1 : x ∈ P i1 := by
            have : x = ry⁻¹ • y := by rw [← hry, smul_smul, inv_mul_cancel₀ hry0, one_smul]
            rw [this]; exact Submodule.smul_mem _ _ hy_mem.2
          have hxj : x ∈ P j := by
            have : x = rz⁻¹ • z := by rw [← hrz, smul_smul, inv_mul_cancel₀ hrz0, one_smul]
            rw [this]; exact Submodule.smul_mem _ _ hz_mem.2
          have hx01 : x ∈ P i0 ⊓ P i1 := ⟨hx_mem.2, hx1⟩
          rw [hinf01, Submodule.mem_span_singleton] at hx01
          obtain ⟨t, ht⟩ := hx01
          have ht0 : t ≠ 0 := fun h => hx_ne (by rw [← ht, h, zero_smul])
          have he₀j : e₀ ∈ P j := by
            have : e₀ = t⁻¹ • x := by rw [← ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
            rw [this]; exact Submodule.smul_mem _ _ hxj
          exact hj he₀j
        have htwo : ∃ p q : V, p ∈ P m ∧ q ∈ P m ∧ p ∈ W ∧ q ∈ W ∧ LinearIndependent ℝ ![p, q] := by
          have haux : ∀ p q : V, p ≠ 0 → q ∉ Submodule.span ℝ {p} → LinearIndependent ℝ ![p, q] := by
            intro p q hp0 hqp
            rw [Fintype.linearIndependent_iff]
            intro g hg r
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one] at hg
            have hg1 : g 1 = 0 := by
              by_contra h1
              apply hqp
              rw [Submodule.mem_span_singleton]
              refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
              have h2 : g 1 • q = -(g 0 • p) := eq_neg_of_add_eq_zero_right hg
              calc (-(g 1)⁻¹ * g 0) • p = (g 1)⁻¹ • (-(g 0 • p)) := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
                _ = (g 1)⁻¹ • (g 1 • q) := by rw [h2]
                _ = q := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
            have hg0 : g 0 = 0 := by
              rw [hg1, zero_smul, add_zero] at hg
              exact (smul_eq_zero.1 hg).resolve_right hp0
            fin_cases r <;> assumption
          by_cases hyx : y ∈ Submodule.span ℝ {x}
          · have hzx : z ∉ Submodule.span ℝ {x} := fun h => hnot_all_col ⟨hyx, h⟩
            exact ⟨x, z, hx_mem.1, hz_mem.1, Submodule.mem_sup_left hx_mem.2, hPjW hz_mem.2,
              haux x z hx_ne hzx⟩
          · exact ⟨x, y, hx_mem.1, hy_mem.1, Submodule.mem_sup_left hx_mem.2,
              Submodule.mem_sup_right hy_mem.2, haux x y hx_ne hyx⟩
        obtain ⟨p, q', hp_m, hq_m, hp_W, hq_W, hli_pq⟩ := htwo
        have hspan_le : Submodule.span ℝ {p, q'} ≤ P m :=
          Submodule.span_le.2 (by intro t ht; rcases ht with rfl | rfl <;> assumption)
        have hspan_dim : Module.finrank ℝ (Submodule.span ℝ {p, q'}) = 2 := by
          have hs : Submodule.span ℝ (Set.range ![p, q']) = Submodule.span ℝ {p, q'} := by
            congr 1; ext t; simp [Fin.exists_fin_two, or_comm]
          rw [← hs, finrank_span_eq_card hli_pq, Fintype.card_fin]
        have hPm_eq : Submodule.span ℝ {p, q'} = P m :=
          Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hspan_dim, hfin_P m])
        rw [← hPm_eq]
        exact Submodule.span_le.2 (by intro t ht; rcases ht with rfl | rfl <;> assumption)
      -- Now every ω i lies in a 3-dimensional subspace of ExteriorAlgebra ℝ V!
      let bW : Module.Basis (Fin 3) ℝ W := (Module.finBasis ℝ W).reindex (finCongr hfinW)
      let g0 : ExteriorAlgebra ℝ V := ExteriorAlgebra.ι ℝ (bW 0 : V) * ExteriorAlgebra.ι ℝ (bW 1 : V)
      let g1 : ExteriorAlgebra ℝ V := ExteriorAlgebra.ι ℝ (bW 0 : V) * ExteriorAlgebra.ι ℝ (bW 2 : V)
      let g2 : ExteriorAlgebra ℝ V := ExteriorAlgebra.ι ℝ (bW 1 : V) * ExteriorAlgebra.ι ℝ (bW 2 : V)
      let U : Submodule ℝ (ExteriorAlgebra ℝ V) := Submodule.span ℝ (Set.range ![g0, g1, g2])
      classical
      letI : Fintype (Set.range ![g0, g1, g2]) := Set.fintypeRange _
      haveI : Module.Finite ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
      have hU_dim : Module.finrank ℝ U ≤ 3 := by
        simpa using (finrank_span_le_card (Set.range ![g0, g1, g2])).trans
          (by simpa using Fintype.card_range_le ![g0, g1, g2])
      have hω_in_U : ∀ i : Fin k, CliffordAlgebra.equivExterior q (B i) ∈ U := by
        intro i
        rw [huv i]
        have huW : u i ∈ W := hallW i (Submodule.subset_span (by simp))
        have hvW : v i ∈ W := hallW i (Submodule.subset_span (by simp))
        let cu := bW.repr ⟨u i, huW⟩
        let cv := bW.repr ⟨v i, hvW⟩
        have hu_eq : u i = cu 0 • (bW 0 : V) + cu 1 • (bW 1 : V) + cu 2 • (bW 2 : V) := by
          have h := congrArg (Subtype.val : W → V) (bW.sum_repr ⟨u i, huW⟩)
          simp only [Fin.sum_univ_three, Submodule.coe_add, Submodule.coe_smul_of_tower] at h
          exact h.symm
        have hv_eq : v i = cv 0 • (bW 0 : V) + cv 1 • (bW 1 : V) + cv 2 • (bW 2 : V) := by
          have h := congrArg (Subtype.val : W → V) (bW.sum_repr ⟨v i, hvW⟩)
          simp only [Fin.sum_univ_three, Submodule.coe_add, Submodule.coe_smul_of_tower] at h
          exact h.symm
        rw [hu_eq, hv_eq]
        have hg0 : g0 ∈ U := Submodule.subset_span ⟨0, rfl⟩
        have hg1 : g1 ∈ U := Submodule.subset_span ⟨1, rfl⟩
        have hg2 : g2 ∈ U := Submodule.subset_span ⟨2, rfl⟩
        have hcalc : ExteriorAlgebra.ι ℝ (cu 0 • (bW 0 : V) + cu 1 • (bW 1 : V) + cu 2 • (bW 2 : V)) *
            ExteriorAlgebra.ι ℝ (cv 0 • (bW 0 : V) + cv 1 • (bW 1 : V) + cv 2 • (bW 2 : V)) =
            (cu 0 * cv 1 - cu 1 * cv 0) • g0 + (cu 0 * cv 2 - cu 2 * cv 0) • g1 +
              (cu 1 * cv 2 - cu 2 * cv 1) • g2 := by
          simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
            ExteriorAlgebra.ι_sq_zero, smul_zero, zero_add, add_zero]
          rw [ext_swap (bW 1 : V) (bW 0 : V), ext_swap (bW 2 : V) (bW 0 : V),
            ext_swap (bW 2 : V) (bW 1 : V)]
          simp only [g0, g1, g2, smul_add, smul_neg, smul_smul, sub_smul]
          rw [mul_comm (cv 0) (cu 1), mul_comm (cv 0) (cu 2), mul_comm (cv 1) (cu 2),
              mul_comm (cv 1) (cu 0), mul_comm (cv 2) (cu 0), mul_comm (cv 2) (cu 1)]
          abel
        rw [hcalc]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hg0)
          (Submodule.smul_mem _ _ hg1)) (Submodule.smul_mem _ _ hg2)
      -- Contradiction: k ≥ 4 linearly independent vectors in U of dim ≤ 3!
      have hli_ω : LinearIndependent ℝ (fun i : Fin k => (⟨CliffordAlgebra.equivExterior q (B i), hω_in_U i⟩ : U)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc' : ∑ i : Fin k, c i • CliffordAlgebra.equivExterior q (B i) = 0 := by
          have := congrArg (Subtype.val : U → ExteriorAlgebra ℝ V) hc
          simpa using this
        have hcB : ∑ i : Fin k, c i • B i = 0 :=
          (CliffordAlgebra.equivExterior q).injective (by simpa [map_sum, map_smul] using hc')
        exact Fintype.linearIndependent_iff.1 (linearIndependent_B q B hsq hanti) c hcB
      have hcard_le : k ≤ Module.finrank ℝ U := by
        simpa using LinearIndependent.fintype_card_le_finrank hli_ω
      omega
  -- Now extract e₀, w i from hstar!
  obtain ⟨e₀, he₀_ne, he₀_in⟩ := hstar
  have hv'_ex : ∀ i : Fin k, ∃ v' : V,
      CliffordAlgebra.equivExterior q (B i) = ExteriorAlgebra.ι ℝ e₀ * ExteriorAlgebra.ι ℝ v' := by
    intro i
    have he₀_mem : e₀ ∈ Submodule.span ℝ {u i, v i} := he₀_in i
    rw [Submodule.mem_span_pair] at he₀_mem
    obtain ⟨a, b, hab⟩ := he₀_mem
    by_cases ha : a = 0
    · have hb0 : b ≠ 0 := fun h => he₀_ne (by rw [← hab, ha, h, zero_smul, zero_smul, add_zero])
      refine ⟨(-(b⁻¹)) • u i, ?_⟩
      rw [huv i, ← hab, ha, zero_smul, zero_add, map_smul, map_smul, smul_mul_assoc, mul_smul_comm,
        smul_smul, mul_neg, mul_inv_cancel₀ hb0, ext_swap (v i) (u i), neg_one_smul, neg_neg]
    · refine ⟨a⁻¹ • v i, ?_⟩
      rw [huv i, ← hab, map_add, map_smul, map_smul, map_smul, add_mul, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul,
        ExteriorAlgebra.ι_sq_zero, smul_zero, add_zero, mul_inv_cancel₀ ha, one_smul]
  choose v' hv' using hv'_ex
  have hBi_eq : ∀ i : Fin k,
      B i = CliffordAlgebra.ι q e₀ * CliffordAlgebra.ι q (v' i) -
        algebraMap ℝ (CliffordAlgebra q) (QuadraticMap.associated (R := ℝ) q e₀ (v' i)) := by
    intro i
    have hsymm : (CliffordAlgebra.equivExterior q).symm
        (ExteriorAlgebra.ι ℝ e₀ * ExteriorAlgebra.ι ℝ (v' i)) =
        CliffordAlgebra.ι q e₀ * CliffordAlgebra.ι q (v' i) -
          algebraMap ℝ (CliffordAlgebra q) (QuadraticMap.associated (R := ℝ) q e₀ (v' i)) := by
      simp only [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_symm,
        CliffordAlgebra.changeFormEquiv_apply, ExteriorAlgebra.ι]
      rw [CliffordAlgebra.changeForm_ι_mul_ι]
      have hneg : (-QuadraticMap.associated (R := ℝ) (-q)) e₀ (v' i) =
          QuadraticMap.associated (R := ℝ) q e₀ (v' i) := by
        simp [QuadraticMap.associated_apply]
      rw [hneg]
    rw [← hsymm, ← hv' i, LinearEquiv.symm_apply_apply]
  have hqe₀ : q e₀ ≠ 0 := by
    intro hq0
    let i0 : Fin k := ⟨0, by omega⟩
    set α := QuadraticMap.associated (R := ℝ) q e₀ (v' i0)
    have hswap := CliffordAlgebra.ι_mul_ι_add_swap (Q := q) e₀ (v' i0)
    have hpolar : QuadraticMap.polar q e₀ (v' i0) = 2 * α := by
      simp only [α, QuadraticMap.associated_apply, QuadraticMap.polar]
      change q (e₀ + v' i0) - q e₀ - q (v' i0) = (2 : ℝ) * (⅟(2 : ℝ) * (q (e₀ + v' i0) - q e₀ - q (v' i0)))
      rw [← mul_assoc, mul_invOf_self, one_mul]
    rw [hpolar] at hswap
    have hvu : CliffordAlgebra.ι q (v' i0) * CliffordAlgebra.ι q e₀ =
        algebraMap ℝ _ (2 * α) - CliffordAlgebra.ι q e₀ * CliffordAlgebra.ι q (v' i0) :=
      eq_sub_of_add_eq' hswap
    have hsq_calc : (B i0) ^ 2 = algebraMap ℝ (CliffordAlgebra q) (α ^ 2 - q e₀ * q (v' i0)) := by
      rw [pow_two, hBi_eq i0]
      set X := CliffordAlgebra.ι q e₀ * CliffordAlgebra.ι q (v' i0)
      have hX2 : X * X = algebraMap ℝ _ (2 * α) * X - algebraMap ℝ _ (q e₀ * q (v' i0)) := by
        calc X * X = CliffordAlgebra.ι q e₀ * (CliffordAlgebra.ι q (v' i0) * CliffordAlgebra.ι q e₀) *
              CliffordAlgebra.ι q (v' i0) := by simp only [X, mul_assoc]
          _ = CliffordAlgebra.ι q e₀ * (algebraMap ℝ _ (2 * α) - X) *
              CliffordAlgebra.ι q (v' i0) := by rw [hvu]
          _ = algebraMap ℝ _ (2 * α) * X -
              (CliffordAlgebra.ι q e₀ * CliffordAlgebra.ι q e₀) *
                (CliffordAlgebra.ι q (v' i0) * CliffordAlgebra.ι q (v' i0)) := by
              simp only [mul_sub, sub_mul, X, mul_assoc]
              rw [← mul_assoc (CliffordAlgebra.ι q e₀) (algebraMap ℝ _ (2 * α)),
                  ← Algebra.commutes (2 * α) (CliffordAlgebra.ι q e₀), mul_assoc]
          _ = algebraMap ℝ _ (2 * α) * X - algebraMap ℝ _ (q e₀ * q (v' i0)) := by
              rw [CliffordAlgebra.ι_sq_scalar, CliffordAlgebra.ι_sq_scalar, ← map_mul]
      calc (X - algebraMap ℝ _ α) * (X - algebraMap ℝ _ α)
          = X * X - X * algebraMap ℝ _ α - algebraMap ℝ _ α * X + algebraMap ℝ _ α * algebraMap ℝ _ α := by
            simp only [sub_mul, mul_sub]; abel
        _ = (algebraMap ℝ _ (2 * α) * X - algebraMap ℝ _ (q e₀ * q (v' i0))) -
            algebraMap ℝ _ (2 * α) * X + algebraMap ℝ _ (α ^ 2) := by
            have h2α : algebraMap ℝ (CliffordAlgebra q) (2 * α) * X =
                algebraMap ℝ _ α * X + algebraMap ℝ _ α * X := by
              rw [two_mul, map_add, add_mul]
            rw [hX2, ← Algebra.commutes α X, ← map_mul (algebraMap ℝ (CliffordAlgebra q)) α α,
                ← pow_two, h2α]
            abel
        _ = algebraMap ℝ _ (α ^ 2 - q e₀ * q (v' i0)) := by
            rw [map_sub]; abel
    rw [hsq i0, hq0, zero_mul, sub_zero] at hsq_calc
    have h1 : (α ^ 2 + 1) • (1 : CliffordAlgebra q) = 0 := by
      rw [add_smul, one_smul, ← Algebra.algebraMap_eq_smul_one, ← hsq_calc, neg_add_cancel]
    have h2 : α ^ 2 + 1 = 0 := (smul_eq_zero.1 h1).resolve_right (one_ne_zero_clifford q)
    nlinarith [sq_nonneg α]
  -- Define orthogonal w i!
  let w : Fin k → V := fun i => v' i - (QuadraticMap.associated (R := ℝ) q e₀ (v' i) / q e₀) • e₀
  have hortho0 : ∀ i : Fin k, QuadraticMap.associated (R := ℝ) q e₀ (w i) = 0 := by
    intro i
    simp only [w, map_sub, map_smul, smul_eq_mul]
    have hself : QuadraticMap.associated (R := ℝ) q e₀ e₀ = q e₀ := by
      rw [QuadraticMap.associated_apply]
      have h2 : q (e₀ + e₀) = 4 * q e₀ := by
        rw [← two_smul ℝ e₀, QuadraticMap.map_smul]; norm_num
      rw [h2]
      change (⅟(2 : ℝ)) * (4 * q e₀ - q e₀ - q e₀) = q e₀
      rw [invOf_eq_inv]
      ring
    rw [hself, div_mul_cancel₀ _ hqe₀, sub_self]
  have hBi_w : ∀ i : Fin k, B i = CliffordAlgebra.ι q e₀ * CliffordAlgebra.ι q (w i) := by
    intro i
    apply (CliffordAlgebra.equivExterior q).injective
    have hp := equivExterior_prod_of_ortho_list q [e₀, w i] (List.pairwise_pair.2 (hortho0 i))
    have hp' : CliffordAlgebra.equivExterior q (CliffordAlgebra.ι q e₀ * CliffordAlgebra.ι q (w i)) =
        ExteriorAlgebra.ι ℝ e₀ * ExteriorAlgebra.ι ℝ (w i) := by simpa using hp
    rw [hp', hv' i]
    simp only [w, map_sub, map_smul, mul_sub, mul_smul_comm, ExteriorAlgebra.ι_sq_zero,
      smul_zero, sub_zero]
  have hortho_w : ∀ i j : Fin k, i ≠ j → QuadraticMap.associated (R := ℝ) q (w i) (w j) = 0 := by
    intro i j hij
    have hmul : ∀ a b : Fin k,
        B a * B b = (-q e₀) • (CliffordAlgebra.ι q (w a) * CliffordAlgebra.ι q (w b)) := by
      intro a b
      rw [hBi_w a, hBi_w b]
      calc CliffordAlgebra.ι q e₀ * CliffordAlgebra.ι q (w a) *
            (CliffordAlgebra.ι q e₀ * CliffordAlgebra.ι q (w b))
          = CliffordAlgebra.ι q e₀ * (CliffordAlgebra.ι q (w a) * CliffordAlgebra.ι q e₀) *
              CliffordAlgebra.ι q (w b) := by simp only [mul_assoc]
        _ = -(CliffordAlgebra.ι q e₀ * CliffordAlgebra.ι q e₀ *
              (CliffordAlgebra.ι q (w a) * CliffordAlgebra.ι q (w b))) := by
              rw [ι_mul_ι_anticomm_of_ortho q (QuadraticMap.associated_isSymm ℝ q e₀ (w a) ▸ hortho0 a)]
              simp only [mul_neg, neg_mul, mul_assoc]
        _ = (-q e₀) • (CliffordAlgebra.ι q (w a) * CliffordAlgebra.ι q (w b)) := by
              rw [CliffordAlgebra.ι_sq_scalar, ← Algebra.smul_def, neg_smul]
    have hadd : B i * B j + B j * B i = 0 := add_eq_zero_iff_eq_neg.2 (hanti i j hij)
    rw [hmul i j, hmul j i, ← smul_add, CliffordAlgebra.ι_mul_ι_add_swap] at hadd
    have hpolar : QuadraticMap.polar q (w i) (w j) = 2 * QuadraticMap.associated (R := ℝ) q (w i) (w j) := by
      simp only [QuadraticMap.associated_apply, QuadraticMap.polar]
      change q (w i + w j) - q (w i) - q (w j) = (2 : ℝ) * (⅟(2 : ℝ) * (q (w i + w j) - q (w i) - q (w j)))
      rw [← mul_assoc, mul_invOf_self, one_mul]
    rw [hpolar, Algebra.algebraMap_eq_smul_one, smul_smul] at hadd
    have hsc : (-q e₀) * (2 * QuadraticMap.associated (R := ℝ) q (w i) (w j)) = 0 :=
      (smul_eq_zero.1 hadd).resolve_right (one_ne_zero_clifford q)
    have h2 : (2 : ℝ) * QuadraticMap.associated (R := ℝ) q (w i) (w j) = 0 :=
      (mul_eq_zero.1 hsc).resolve_left (neg_ne_zero.2 hqe₀)
    linarith
  exact ⟨e₀, w, hqe₀, hortho0, hortho_w, hBi_w⟩

private lemma star_prod_mem_exteriorPower
    {V : Type} [AddCommGroup V] [Module ℝ V] (q : QuadraticForm ℝ V)
    {k : ℕ} (B : Fin k → CliffordAlgebra q) (e₀ : V) (w : Fin k → V)
    (hortho0 : ∀ i, QuadraticMap.associated (R := ℝ) q e₀ (w i) = 0)
    (hortho_w : ∀ i j, i ≠ j → QuadraticMap.associated (R := ℝ) q (w i) (w j) = 0)
    (hBi : ∀ i, B i = CliffordAlgebra.ι q e₀ * CliffordAlgebra.ι q (w i))
    (l : List (Fin k)) (hnd : l.Nodup) :
    CliffordAlgebra.equivExterior q ((l.map B).prod) ∈
      ExteriorAlgebra.exteriorPower ℝ (2 * ((l.length + 1) / 2)) V := by
  have haux : ∀ (l : List (Fin k)), l.Nodup →
      ∃ r : ℝ, (l.map B).prod =
        if l.length % 2 = 0 then
          r • (l.map (fun i => CliffordAlgebra.ι q (w i))).prod
        else
          r • (CliffordAlgebra.ι q e₀ * (l.map (fun i => CliffordAlgebra.ι q (w i))).prod) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨1, by simp⟩
    | cons a tl ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨r, hr⟩ := ih hnd.2
      simp only [List.map_cons, List.prod_cons, List.length_cons, hr]
      by_cases hev : tl.length % 2 = 0
      · have hodd : (tl.length + 1) % 2 ≠ 0 := by omega
        simp only [hev, hodd, ↓reduceIte]
        refine ⟨r, ?_⟩
        rw [hBi a, mul_smul_comm, mul_assoc]
      · have hev' : (tl.length + 1) % 2 = 0 := by omega
        simp only [hev, hev', ↓reduceIte]
        refine ⟨(-q e₀) * r, ?_⟩
        rw [hBi a, mul_smul_comm]
        have hanti0 : CliffordAlgebra.ι q (w a) * CliffordAlgebra.ι q e₀ =
            -(CliffordAlgebra.ι q e₀ * CliffordAlgebra.ι q (w a)) :=
          ι_mul_ι_anticomm_of_ortho q (QuadraticMap.associated_isSymm ℝ q e₀ (w a) ▸ hortho0 a)
        calc r • (CliffordAlgebra.ι q e₀ * CliffordAlgebra.ι q (w a) *
              (CliffordAlgebra.ι q e₀ * (tl.map (fun i => CliffordAlgebra.ι q (w i))).prod))
            = r • (CliffordAlgebra.ι q e₀ * (CliffordAlgebra.ι q (w a) * CliffordAlgebra.ι q e₀) *
                (tl.map (fun i => CliffordAlgebra.ι q (w i))).prod) := by simp only [mul_assoc]
          _ = r • (-(CliffordAlgebra.ι q e₀ * CliffordAlgebra.ι q e₀ *
                (CliffordAlgebra.ι q (w a) * (tl.map (fun i => CliffordAlgebra.ι q (w i))).prod))) := by
                rw [hanti0]; simp only [mul_neg, neg_mul, mul_assoc]
          _ = (-q e₀ * r) • (CliffordAlgebra.ι q (w a) *
                (tl.map (fun i => CliffordAlgebra.ι q (w i))).prod) := by
                rw [CliffordAlgebra.ι_sq_scalar, ← Algebra.smul_def, smul_neg, smul_smul, mul_comm, ← neg_smul, neg_mul]
  obtain ⟨r, hr⟩ := haux l hnd
  have hpw_w : (l.map w).Pairwise (fun u v => QuadraticMap.associated (R := ℝ) q u v = 0) := by
    rw [List.pairwise_map]
    exact hnd.imp (fun {a b} hab => hortho_w a b hab)
  rw [hr]
  by_cases hev : l.length % 2 = 0
  · simp only [hev, ↓reduceIte, map_smul]
    have hmap : l.map (fun i => CliffordAlgebra.ι q (w i)) = (l.map w).map (CliffordAlgebra.ι q) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, equivExterior_prod_of_ortho_list q (l.map w) hpw_w]
    have hlen : 2 * ((l.length + 1) / 2) = (l.map w).length := by simp; omega
    rw [hlen]
    exact Submodule.smul_mem _ _ (prod_mem_exteriorPower (l.map w))
  · simp only [hev, ↓reduceIte, map_smul]
    have hpw_ew : (e₀ :: l.map w).Pairwise (fun u v => QuadraticMap.associated (R := ℝ) q u v = 0) := by
      refine List.pairwise_cons.2 ⟨?_, hpw_w⟩
      intro v hv
      rcases List.mem_map.1 hv with ⟨i, _, rfl⟩
      exact hortho0 i
    have hmap : CliffordAlgebra.ι q e₀ * (l.map (fun i => CliffordAlgebra.ι q (w i))).prod =
        ((e₀ :: l.map w).map (CliffordAlgebra.ι q)).prod := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, equivExterior_prod_of_ortho_list q (e₀ :: l.map w) hpw_ew]
    have hlen : 2 * ((l.length + 1) / 2) = (e₀ :: l.map w).length := by simp; omega
    rw [hlen]
    exact Submodule.smul_mem _ _ (prod_mem_exteriorPower (e₀ :: l.map w))

-- Final Theorem

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ _ q _ k hk B hb hsq hanti θ
  dsimp only
  intro grade hgrade heven basis A
  set indices := List.finRange k
  set c : Fin k → ℝ := fun i => Real.cos (θ i / 2)
  set s : Fin k → ℝ := fun i => Real.sin (θ i / 2)
  set rotor : Fin k → CliffordAlgebra q :=
    fun i => algebraMap ℝ (CliffordAlgebra q) (c i) + s i • B i
  set rotorRev : Fin k → CliffordAlgebra q :=
    fun i => algebraMap ℝ (CliffordAlgebra q) (c i) - s i • B i
  set subsetProduct : Finset (Fin k) → CliffordAlgebra q :=
    fun S => ((S.sort (· ≤ ·)).map B).prod
  set coefficient : Finset (Fin k) → ℝ := fun S =>
    let product := (indices.map (stepMat c s S)).prod
    product 0 0 + product 0 1
  have hrev_rotor : ∀ i : Fin k, CliffordAlgebra.reverse (rotor i) = rotorRev i := by
    intro i
    simp only [rotor, rotorRev, map_add, map_smul, CliffordAlgebra.reverse.commutes,
      reverse_of_mem_exteriorPower_two q (hb i), smul_neg, sub_eq_add_neg]
  have hloop_eq : (indices.map rotor).prod *
      (indices.map (fun i => CliffordAlgebra.reverse (rotor i))).prod =
      ∑ S : Finset (Fin k), coefficient S • subsetProduct S := by
    have hmap : indices.map (fun i => CliffordAlgebra.reverse (rotor i)) = indices.map rotorRev :=
      List.map_congr_left fun i _ => hrev_rotor i
    rw [hmap]
    have hpw : indices.Pairwise (· < ·) := List.pairwise_lt_finRange k
    have hexp := (loop_expansion_aux B c s hsq hanti indices hpw).1
    have htofin : indices.toFinset = (Finset.univ : Finset (Fin k)) := by
      ext i; simp [indices]
    rw [htofin, Finset.powerset_univ] at hexp
    exact hexp
  have hterm_grade : ∀ S : Finset (Fin k),
      coefficient S = 0 ∨
        CliffordAlgebra.equivExterior q (subsetProduct S) ∈
          ExteriorAlgebra.exteriorPower ℝ (2 * ((S.card + 1) / 2)) V := by
    intro S
    by_cases hk4 : 4 ≤ k
    · right
      obtain ⟨e₀, w, _, hortho0, hortho_w, hBi⟩ := star_of_four_le q hk4 B hb hsq hanti
      have h := star_prod_mem_exteriorPower q B e₀ w hortho0 hortho_w hBi
        (S.sort (· ≤ ·)) (S.sort_nodup (· ≤ ·))
      simpa [subsetProduct, Finset.length_sort] using h
    · have hcard_le : S.card ≤ 3 := by
        have h1 : S.card ≤ Fintype.card (Fin k) := Finset.card_le_univ S
        simp only [Fintype.card_fin] at h1
        omega
      have h0123 : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
      rcases h0123 with h0 | h1 | h2 | h3
      · right
        rw [Finset.card_eq_zero.1 h0]
        simp only [subsetProduct, Finset.sort_empty, List.map_nil, List.prod_nil, Finset.card_empty]
        have h1' : CliffordAlgebra.equivExterior q (1 : CliffordAlgebra q) = 1 := by
          simp [CliffordAlgebra.equivExterior]
        rw [h1']
        exact one_mem_exteriorPower_zero
      · right
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
        simpa [subsetProduct] using hb i
      · right
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have hsort : ({a, b} : Finset (Fin k)).sort (· ≤ ·) = [a, b] := by
            have := sort_insert_of_lt a {b} (by simpa using hlt)
            simpa using this
          simp only [subsetProduct, hsort, List.map_cons, List.map_nil, List.prod_cons,
            List.prod_nil, mul_one, Finset.card_pair hab]
          exact bivector_mul_mem_grade2 q (hb a) (hb b) (hanti a b hab)
        · have hsort : ({a, b} : Finset (Fin k)).sort (· ≤ ·) = [b, a] := by
            rw [Finset.pair_comm]
            have := sort_insert_of_lt b {a} (by simpa using hgt)
            simpa using this
          simp only [subsetProduct, hsort, List.map_cons, List.map_nil, List.prod_cons,
            List.prod_nil, mul_one, Finset.card_pair hab]
          exact bivector_mul_mem_grade2 q (hb b) (hb a) (hanti b a (Ne.symm hab))
      · left
        have hk3 : k = 3 := by
          have h1 : S.card ≤ Fintype.card (Fin k) := Finset.card_le_univ S
          simp only [Fintype.card_fin] at h1
          omega
        subst hk3
        have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h3)
        subst hSu
        exact coeff_eq_zero_of_k_three c s
  have hgrade_iff : ∀ S : Finset (Fin k),
      (S.card = grade ∨ S.card + 1 = grade) ↔ 2 * ((S.card + 1) / 2) = grade := by
    intro S
    obtain ⟨m, rfl⟩ := heven
    omega
  set P_pred : Finset (Fin k) → Prop := fun S => S.card = grade ∨ S.card + 1 = grade
  have hcomp_mem : CliffordAlgebra.equivExterior q
      (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.filter P_pred,
        coefficient S • subsetProduct S) ∈ ExteriorAlgebra.exteriorPower ℝ grade V := by
    rw [map_sum]
    refine Submodule.sum_mem _ fun S hS => ?_
    rw [map_smul]
    rcases hterm_grade S with h0 | hmem
    · rw [h0, zero_smul]; exact Submodule.zero_mem _
    · have hP : P_pred S := (Finset.mem_filter.1 hS).2
      rw [(hgrade_iff S).1 hP] at hmem
      exact Submodule.smul_mem _ _ hmem
  split_ifs with hA
  · rw [hloop_eq]
    have hsplit : (∑ S : Finset (Fin k), coefficient S • subsetProduct S) =
        (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.filter P_pred,
          coefficient S • subsetProduct S) +
        (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun S => ¬P_pred S),
          coefficient S • subsetProduct S) := by
      rw [Finset.sum_filter_add_sum_filter_not, Finset.powerset_univ]
    rw [hsplit, map_add, map_add, Finsupp.add_apply]
    have hrest0 : basis.ExteriorAlgebra.repr
        (CliffordAlgebra.equivExterior q
          (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun S => ¬P_pred S),
            coefficient S • subsetProduct S)) A = 0 := by
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_eq_zero fun S hS => ?_
      rcases hterm_grade S with h0 | hmem
      · rw [h0, zero_smul]
      · have hnotP : ¬P_pred S := (Finset.mem_filter.1 hS).2
        have hne_g : A.card ≠ 2 * ((S.card + 1) / 2) := by
          rw [hA]
          exact fun h => hnotP ((hgrade_iff S).2 h.symm)
        rw [repr_eq_zero_of_mem_exteriorPower basis hmem hne_g, smul_zero]
    rw [hrest0, add_zero]; rfl
  · exact repr_eq_zero_of_mem_exteriorPower basis hcomp_mem hA
