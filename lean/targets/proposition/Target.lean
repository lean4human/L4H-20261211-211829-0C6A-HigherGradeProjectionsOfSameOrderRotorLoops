import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (q : QuadraticForm ℝ V), q.Nondegenerate →
    ∀ (k : ℕ), 1 ≤ k →
    ∀ (B : Fin k → CliffordAlgebra q),
      (∀ i, CliffordAlgebra.equivExterior q (B i) ∈ ExteriorAlgebra.exteriorPower ℝ 2 V) →
      (∀ i, B i ^ 2 = -1) →
      (∀ i j, i ≠ j → B i * B j = -(B j * B i)) →
      ∀ (θ : Fin k → ℝ),
        let indices := List.finRange k
        let c : Fin k → ℝ := fun i => Real.cos (θ i / 2)
        let s : Fin k → ℝ := fun i => Real.sin (θ i / 2)
        let rotor : Fin k → CliffordAlgebra q :=
          fun i => algebraMap ℝ (CliffordAlgebra q) (c i) + s i • B i
        let loop := (indices.map rotor).prod *
          (indices.map (fun i => CliffordAlgebra.reverse (rotor i))).prod
        let subsetProduct : Finset (Fin k) → CliffordAlgebra q :=
          fun S => ((S.sort (· ≤ ·)).map B).prod
        let step : Finset (Fin k) → Fin k → Matrix (Fin 2) (Fin 2) ℝ :=
          fun S i row col =>
            if i ∈ S then
              if row = 0 ∧ col = 0 then c i * s i else -(c i * s i)
            else if row = col then c i ^ 2
            else if row = 0 then s i ^ 2 else -(s i ^ 2)
        let coefficient : Finset (Fin k) → ℝ := fun S =>
          let product := (indices.map (step S)).prod
          product 0 0 + product 0 1
        ∀ (grade : ℕ), 2 ≤ grade → Even grade →
          let component : CliffordAlgebra q :=
            Finset.sum
              ((Finset.univ : Finset (Fin k)).powerset.filter
                (fun S => S.card = grade ∨ S.card + 1 = grade))
              (fun S => coefficient S • subsetProduct S)
          ∀ (basis : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
            (A : Finset (Fin (Module.finrank ℝ V))),
            basis.ExteriorAlgebra.repr (CliffordAlgebra.equivExterior q component) A =
              if A.card = grade then
                basis.ExteriorAlgebra.repr (CliffordAlgebra.equivExterior q loop) A
              else 0
