import AWGNNormedCentroidNormality

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

theorem weighted_selected_convergent_block_lower {m k d : Nat} (hk : 1≤k)
    (X : Nat→Fin m→Fin d→R) (T : Nat→R)
    (L : List (CentroidBlock m))
    (hSites : (L.flatMap (fun B=>List.ofFn B.ix)).Nodup)
    (w : (B : CentroidBlock m)→Nat→Fin (B.n+1)→R)
    (hm : ∀ B∈L,∀ t,finSum (w B t)=1)
    (hweight : ∀ η:R,0<η→∃ N,∀ t,N≤t→
      (∀ B∈L,∀ i,0≤w B t i) ∧
      (∀ B∈L,∀ C∈L,∀ i j,w B t i*w C t j≤1/4+η))
    (v : CentroidBlock m→Fin d→R)
    (P : List (CentroidBlock m×CentroidBlock m))
    (count : 4*((k:R)*(k:R)-(k:R))≤8*(P.length:R))
    (du : NoMixedOrientation P)
    (me : ∀ e∈P,e.1∈L ∧ e.2∈L ∧ e.1≠e.2)
    (good : 0≤(P.map (fun e=>dot (v e.1) (v e.2))).foldr (·+·) 0)
    (hv : ∀ B∈L, (∃ e∈P, B=e.1 ∨ B=e.2)→∀ j,RealConverges (fun t=>T t*
      coordinates (fun i=>X t (B.ix i)) (w B t) j) (v B j))
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  let V := fun t (B : CentroidBlock m)=>coordinates (fun i=>X t (B.ix i)) (w B t)
  let f := fun t (e : CentroidBlock m×CentroidBlock m)=>(T t*T t)*dot (V t e.1) (V t e.2)
  let g := fun (e : CentroidBlock m×CentroidBlock m)=>dot (v e.1) (v e.2)
  have ct e (em : e∈P) : RealConverges (fun t=>f t e) (g e) := by
    have H := limit_dot (fun t j=>T t*V t e.1 j) (fun t j=>T t*V t e.2 j)
      (v e.1) (v e.2) (hv _ (me e em).1 ⟨e,em,Or.inl rfl⟩) (hv _ (me e em).2.1 ⟨e,em,Or.inr rfl⟩)
    have E : (fun t=>dot (fun j=>T t*V t e.1 j) (fun j=>T t*V t e.2 j))=fun t=>f t e := by
      funext t
      dsimp [f]
      rw [dot_scale_left_real,dot_scale_right_real]
      grind
    rwa [E] at H
  have Lm : 0≤(P.map g).foldr (·+·) 0 := good
  have cv := limit_fixed_list_fold P f g ct
  intro ε he
  let K : R := 4*((k:R)*(k:R)-(k:R))
  have K0 : 0≤K := by
    have A := nat_real_le hk
    have B := AwgnFieldToolkit.mul_nonneg (nat_real_nonnegative k) (show 0≤(k:R)-1 by grind)
    dsimp [K]
    grind
  let η := ε/(8*(K+1))
  have ep : 0<η := by
    have H := AwgnFieldToolkit.mul_pos he (inverse_positive_of_positive (8*(K+1)) (by grind))
    dsimp [η]
    grind
  have E : η*(8*(K+1))=ε := AwgnFieldToolkit.div_mul_cancel (by grind)
  have Hη : 4*η*K≤ε/2 := by
    have J := AwgnFieldToolkit.le_of_lt ep
    grind
  obtain ⟨N,hN⟩ := hweight η ep
  obtain ⟨M,hM⟩ := cv (ε/16) (by grind)
  refine ⟨N+M,fun t ht=>?_⟩
  have W := hN t (by omega)
  have Sμ := weighted_selected_singular_energy (X t) (T t*T t) (1/4+η) (by grind)
    L hSites (fun B=>w B t) W.1 (fun B bm=>hm B bm t) W.2 P du
    me φ φ0 φ1
  change 2*(P.length:R)+2*(P.map (f t)).foldr (·+·) 0≤_ at Sμ
  have S := (hM t (by omega)).2
  let F := orderedTangentEnergy φ (T t*T t) (X t)
  change K-ε≤F
  by_cases high : K≤F
  · grind
  · have A := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (show F≤K by grind)
      (show 0≤4*η by grind)
    have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_left Sμ (show 0≤(4:R) by grind)
    change 4*(2*(P.length:R)+2*(P.map (f t)).foldr (·+·) 0)≤4*((1/4+η)*F) at B
    change K≤8*(P.length:R) at count
    grind

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
