import AWGNSpanningTailAssembly

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_succ finSum_zero_size finSum_nonneg)
open PlanarAux (Point detWeightA detWeightB detWeightC)

def tailPoint {m : Nat} (q : Fin (m+2)→R) : Point :=
  ⟨normalTail q 0,normalTail q 1⟩

theorem span_convex_weights_common_tail {m : Nat}
    (A : Nat→Fin m→Fin (m+2)→R) (Y : Nat→Fin 3→Fin (m+2)→R)
    (h : ∀ t,TrivialKernel (normalHead (A t)))
    (hY : ∀ t i j,dot (A t i) (Y t j)=0)
    (w N : Nat→Fin 3→R) (s : Nat→R) (C : R)
    (hw : ∀ t i,0<w t i) (hN0 : ∀ t i,0≤N t i) (hs : ∀ t,0≤s t) (hC : 0≤C)
    (A₀ B₀ C₀ : Point) (nv : Fin 3→R)
    (hWA : RealConverges (fun t=>w t 0*(tailPoint (Y t 0)).x) A₀.x)
    (hWAy : RealConverges (fun t=>w t 0*(tailPoint (Y t 0)).y) A₀.y)
    (hWB : RealConverges (fun t=>w t 1*(tailPoint (Y t 1)).x) B₀.x)
    (hWBy : RealConverges (fun t=>w t 1*(tailPoint (Y t 1)).y) B₀.y)
    (hWC : RealConverges (fun t=>w t 2*(tailPoint (Y t 2)).x) C₀.x)
    (hWCy : RealConverges (fun t=>w t 2*(tailPoint (Y t 2)).y) C₀.y)
    (hv : ∀ i,RealConverges (fun t=>w t i*N t i) (nv i)) (hv0 : ∀ i,0<nv i)
    (hnsmall : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (p q r : R) (hp : 0<p) (hq : 0<q) (hr : 0<r) (hd : PlanarAux.perp A₀ B₀≠0)
    (hx : p*A₀.x+q*B₀.x+r*C₀.x=0) (hy : p*A₀.y+q*B₀.y+r*C₀.y=0) :
    ∃ J : Nat, ∃ α : Nat→Fin 3→R, ∃ L : Nat→R,
      (∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧ (∀ t,0≤L t) ∧
      (∀ t i,N (t+J) i≤L t*α t i) ∧
      (∀ t,coordinates (Y (t+J)) (α t)=fun _=>0) ∧
      RealConverges (fun t=>(2*C*finSum (fun i=>α t i*N (t+J) i))*s (t+J)*s (t+J)*L t) 0 := by
  let a := fun t : Nat=>(⟨w t 0*(tailPoint (Y t 0)).x,w t 0*(tailPoint (Y t 0)).y⟩ : Point)
  let b := fun t : Nat=>(⟨w t 1*(tailPoint (Y t 1)).x,w t 1*(tailPoint (Y t 1)).y⟩ : Point)
  let c := fun t : Nat=>(⟨w t 2*(tailPoint (Y t 2)).x,w t 2*(tailPoint (Y t 2)).y⟩ : Point)
  let d := fun t=>coeffThree (detWeightA (a t) (b t) (c t)) (detWeightB (a t) (b t) (c t)) (detWeightC (a t) (b t))
  let d0 := coeffThree (detWeightA A₀ B₀ C₀) (detWeightB A₀ B₀ C₀) (detWeightC A₀ B₀)
  have pAB := PlanarAux.limit_planar_perp a b A₀ B₀ hWA hWAy hWB hWBy
  have pBC := PlanarAux.limit_planar_perp b c B₀ C₀ hWB hWBy hWC hWCy
  have pCA := PlanarAux.limit_planar_perp c a C₀ A₀ hWC hWCy hWA hWAy
  have dlim i : RealConverges (fun t=>d t i) (d0 i) := by
    have F : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases F with E|E|E <;> subst i
    · exact limit_mul _ _ _ _ pAB pBC
    · exact limit_mul _ _ _ _ pAB pCA
    · exact limit_mul _ _ _ _ pAB pAB
  obtain ⟨dA,dB,dC⟩ := PlanarAux.det_weights_strict_if_positive_span A₀ B₀ C₀ p q r hp hq hr hd hx hy
  have dq i : 0<d0 i := by
    unfold d0 coeffThree
    split
    · exact dA
    · split
      · exact dB
      · exact dC
  let raw := fun t i=>d t i*w t i
  obtain ⟨ell,up,ell0,up0,J₀,Jbounds⟩ := positive_sequence_family_boxes
    (fun t i=>raw t i*N t i) (fun i=>d0 i*nv i)
    (fun i=>by
      have E := limit_mul _ _ _ _ (dlim i) (hv i)
      have eq : (fun t=>raw t i*N t i)=(fun t=>d t i*(w t i*N t i)) := by
        funext t
        dsimp [raw]
        grind
      rwa [eq])
    (fun i=>AwgnFieldToolkit.mul_pos (dq i) (hv0 i))
  obtain ⟨J₁,Hcancel⟩ := PlanarAux.eventual_positive_barycentric_cancellation
    a b c A₀ B₀ C₀ hWA hWAy hWB hWBy hWC hWCy p q r hp hq hr hd hx hy
  let J := J₀+J₁
  let α := fun t=>normalizedWeights (raw (t+J))
  let z := fun t=>ell/finSum (raw (t+J))
  let L := fun t=>balancedMajorizer (N (t+J)) (z t)
  have dpos t i : 0<d (t+J) i := by
    have H := Hcancel (t+J) (by dsimp [J];omega)
    unfold d coeffThree
    split
    · exact H.1
    · split
      · exact H.2.1
      · exact H.2.2.1
  have raw0 t i : 0<raw (t+J) i := AwgnFieldToolkit.mul_pos (dpos t i) (hw _ i)
  have mass0 t : 0<finSum (raw (t+J)) := positive_weight_mass _ (by omega) (raw0 t)
  have hα t i : 0≤α t i := by
    have Rr := AwgnFieldToolkit.mul_pos (raw0 t i) (inverse_positive_of_positive _ (mass0 t))
    change 0≤raw (t+J) i/finSum (raw (t+J))
    grind
  have hmass t : finSum (α t)=1 := normalized_weights_mass_one _ (mass0 t)
  have bounds t : 0<z t ∧ ∀ i,z t≤α t i*N (t+J) i ∧ α t i*N (t+J) i≤(up/ell)*z t :=
    normalized_weights_ratio_bounds (raw (t+J)) (N (t+J)) ell up (mass0 t) ell0
      (fun i=>Jbounds _ (by dsimp [J];omega) i)
  have L0 t : 0≤L t :=
    le_div_of_mul_le 0 _ _ (bounds t).1 (by
      have H := finSum_nonneg (fun i=>N (t+J) i*N (t+J) i)
        (fun i=>AwgnFieldToolkit.mul_nonneg (hN0 _ i) (hN0 _ i))
      grind)
  have B t i : N (t+J) i≤L t*α t i :=
    balanced_majorizer_controls _ _ _ (bounds t).1 (hN0 _) (hα t) (fun i=>(bounds t).2 i |>.1) i
  have lbudget := reciprocal_balance_coefficient_tends_zero
    (fun t=>N (t+J)) α z (fun t=>s (t+J)) C (up/ell) (fun t=>(bounds t).1) hC
    (fun t=>hs _) (fun t=>hN0 _) hα (fun i=>convergence_after_common_tail _ _ (hnsmall i) J)
    (fun t i=>(bounds t).2 i |>.2)
  refine ⟨J,α,L,hα,hmass,L0,B,?_,lbudget⟩
  intro t
  apply coordinates_normalized_weights_zero (Y (t+J)) (raw (t+J)) (mass0 t)
  have hsum (j : Fin 2) :
      finSum (fun i=>raw (t+J) i*normalTail (Y (t+J) i) j)=0 := by
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    change (detWeightA (a (t+J)) (b (t+J)) (c (t+J))*w (t+J) 0)*normalTail (Y (t+J) 0) j+
      ((detWeightB (a (t+J)) (b (t+J)) (c (t+J))*w (t+J) 1)*normalTail (Y (t+J) 1) j+
      ((detWeightC (a (t+J)) (b (t+J))*w (t+J) 2)*normalTail (Y (t+J) 2) j+0))=0
    have H := Hcancel (t+J) (by dsimp [J];omega)
    have Q : j=0 ∨ j=1 := by omega
    rcases Q with E|E
    · subst j
      have Q := H.2.2.2.1
      change detWeightA (a (t+J)) (b (t+J)) (c (t+J))*(w (t+J) 0*normalTail (Y (t+J) 0) 0)+
        detWeightB (a (t+J)) (b (t+J)) (c (t+J))*(w (t+J) 1*normalTail (Y (t+J) 1) 0)+
        detWeightC (a (t+J)) (b (t+J))*(w (t+J) 2*normalTail (Y (t+J) 2) 0)=0 at Q
      simpa only [AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.mul_assoc,Lean.Grind.Semiring.add_assoc] using Q
    · subst j
      have Q := H.2.2.2.2
      change detWeightA (a (t+J)) (b (t+J)) (c (t+J))*(w (t+J) 0*normalTail (Y (t+J) 0) 1)+
        detWeightB (a (t+J)) (b (t+J)) (c (t+J))*(w (t+J) 1*normalTail (Y (t+J) 1) 1)+
        detWeightC (a (t+J)) (b (t+J))*(w (t+J) 2*normalTail (Y (t+J) 2) 1)=0 at Q
      simpa only [AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.mul_assoc,Lean.Grind.Semiring.add_assoc] using Q
  have e := normal_tail_pair_cancellation (A (t+J)) (h (t+J)) (Y (t+J))
    (raw (t+J)) (hY (t+J)) (hsum 0) (hsum 1)
  exact fun j=>congrFun e j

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
