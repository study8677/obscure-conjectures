import AWGNOwnedDegenerateThreeCanonicalGeometry
import AWGNFixedOrthogonalInverse
import AWGNOppositeProjectionPreparation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates basisVec finSum CoordinateIndependent dot_comm)
open PlanarAux (score perp)

set_option maxHeartbeats 1600000 in
theorem owned_degenerate_three_geometry_original_frame {n f : Nat}
    (V : Nat→Fin n→Fin (n+2)→R) (hind : ∀ t,CoordinateIndependent (V t))
    (V0 : Fin n→Fin (n+2)→R) (ha : ∀ i j,RealConverges (fun t=>V t i j) (V0 i j))
    (Nowner : Nat→Fin n→R) (H : R)
    (X : Nat→Fin (3+f)→Fin (n+2)→R)
    (w N : Nat→Fin (3+f)→R) (mass : Fin (3+f)→R)
    (s : Nat→R) (C : R)
    (n0 : ∀ t i,0≤N t i) (sp : ∀ t,0≤s t) (c0 : 0≤C)
    (hw : ∀ t i,0<w t i) (hshr : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (nW : ∀ i,RealConverges (fun t=>w t i*N t i) (mass i))
    (mpA : ∀ i : Fin 2,0<mass (general_degenerateFirst (f:=f) i))
    (hf : ∀ t i,w t (general_degenerateFinite (f:=f) i)=1)
    (v : Fin (3+f)→Fin (n+2)→R)
    (hv : ∀ i j,RealConverges (fun t=>w t i*X t i j) (v i j))
    (cap : ∀ t i j,realAbs (axisDefect (V t) i j)≤H*(s t*Nowner t i)*(s t*Nowner t j))
    (mix : ∀ t i j,realAbs (dot (X t i) (V t j))≤C*(s t*Nowner t j)*N t i)
    (shrO : ∀ i,RealConverges (fun t=>s t*Nowner t i) 0)
    (nzA : ∀ i : Fin 2,0<dot (v (general_degenerateFirst i)) (v (general_degenerateFirst i)))
    (nzB : 0<dot (v general_degenerateThird) (v general_degenerateThird))
    (opp : ∃ p q:R,0<p ∧ 0<q ∧ ∀ j,p*v (general_degenerateFirst 0) j+q*v (general_degenerateFirst 1) j=0)
    (cross : ∀ (i j : Fin (3+f)),i≠j→
      (i=general_degenerateFirst 0 ∨ i=general_degenerateFirst 1 ∨ i=general_degenerateThird) →
      dot (v i) (v j)≤0) :
    ∃ J JA U₀ : Nat,∃ (α : Nat→Fin 2→R) (LA ρ : Nat→R) (c : R),
      let τ := fun t : Nat=>((t+J)+JA)+U₀
      let ia := general_degenerateFirst (f:=f)
      let ib := general_degenerateThird (f:=f)
      let ir := general_degenerateFinite (f:=f)
      let Y := fun t i=>orthogonalResidual (V t) (hind t) (X t i)
      let U := fun t=>coordinates (fun i=>X (τ t) (ia i)) (α t)
      (∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧ (∀ t,0≤LA t) ∧
      (∀ t i,N (τ t) (ia i)≤LA t*α t i) ∧
      RealConverges (fun t=>(2*C*finSum (fun i=>α t i*N (τ t) (ia i)))*s (τ t)*s (τ t)*LA t) 0 ∧
      (∀ t j,orthogonalResidual (V (τ t)) (hind (τ t)) (U t) j=ρ t*Y (τ t) ib j) ∧
      0≤c ∧ (∀ t,realAbs (ρ t)*(2*C*N (τ t) ib)≤c*(2*C*finSum (fun i=>α t i*N (τ t) (ia i)))) ∧
      (∀ j,RealConverges (fun t=>w (τ t) ib*Y (τ t) ib j) (v ib j)) ∧
      (∀ r j,RealConverges (fun t=>Y (τ t) (ir r) j) (v (ir r) j)) ∧
      (∀ r j,RealConverges (fun t=>X (τ t) (ir r) j) (v (ir r) j)) ∧
      (∀ r l,0≤dot (v (ir r)) (v (ir l))) := by
  let ia := general_degenerateFirst (f:=f)
  let ib := general_degenerateThird (f:=f)
  let ir := general_degenerateFinite (f:=f)
  obtain ⟨Q,cQ,no,proj⟩ := opposite_canonical_projection_inputs V V0 hind ha s Nowner H C shrO
    X w v (fun t i=>AwgnFieldToolkit.le_of_lt (hw t i)) hv N (fun i=>⟨mass i,nW i⟩) cap mix
  let E := fun t i=>Q.run (V t i)
  obtain ⟨U₀,HU⟩ := normal_head_eventually_trivial E cQ
  let E' := fun t=>E (t+U₀)
  let hE' := fun t=>fixed_map_preserves_frame_independence Q (V (t+U₀)) (hind (t+U₀))
  let X' := fun t i=>Q.run (X (t+U₀) i)
  let v' := fun i=>Q.run (v i)
  let z := fun i=>arbitraryOppositePoint (v' i)
  have ds i j : score (z i) (z j)=dot (v i) (v j) := by
    unfold z v'
    rw [←arbitrary_opposite_point_score (no i),Q.dot_preserve]
  have dir : PlanarAux.OppositePlanarRays (z (ia 0)) (z (ia 1)) := by
    obtain ⟨p,q,hp,hq,h⟩ := opp
    have I : vectorMix (v (ia 0)) (v (ia 1)) p q=fun _=>0 := funext h
    have J := Q.mix_preserve (v (ia 0)) (v (ia 1)) p q
    rw [I,fixed_orthogonal_map_zero] at J
    exact ⟨p,q,hp,hq,(congrFun J (Fin.natAdd n (0:Fin 2))).symm,
      (congrFun J (Fin.natAdd n (1:Fin 2))).symm⟩
  have nz i (p : 0<dot (v i) (v i)) : ∃ j,v' i j≠0 := by
    classical
    by_cases h : ∃ j,v' i j≠0
    · exact h
    · have hzero j : v' i j=0 := by
        by_cases e : v' i j=0
        · exact e
        · exact False.elim (h ⟨j,e⟩)
      have D := Q.dot_preserve (v i) (v i)
      change dot (v' i) (v' i)=_ at D
      rw [show v' i=(fun _=>0) from funext hzero,AwgnFieldProjection.dot_zero_right] at D
      grind
  have sh (f : Nat→R) (a : R) (h : RealConverges f a) : RealConverges (fun t=>f (t+U₀)) a :=
    convergence_after_common_tail _ _ h U₀
  obtain ⟨J,JA,α,LA,ρ,c,a0,a1,l0,bal,aL,line,c0',rat,fL,xL,fd⟩ :=
    owned_degenerate_three_canonical_geometry E' hE' (fun t=>HU (t+U₀) (by omega)) X'
      (fun t=>w (t+U₀)) (fun t=>N (t+U₀)) mass (fun t=>s (t+U₀)) C
      (fun t=>n0 (t+U₀)) (fun t=>sp (t+U₀)) c0 (fun t=>hw (t+U₀)) (fun i=>sh _ _ (hshr i))
      (fun i=>sh _ _ (nW i)) mpA (fun t=>hf (t+U₀)) v' no
      (fun i j=>sh _ _ (proj i j))
      (fun i j=>by simpa only [X',v',fixed_orthogonal_map_scale] using sh _ _ (Q.preserves_limits _ _ (hv i) j))
      (fun i=>nz _ (nzA i)) (nz _ nzB) dir (fun i j ne h=>by rw [ds];exact cross i j ne h)
  let τ := fun t=>((t+J)+JA)+U₀
  have tail (f : Nat→R) (a : R) (h : RealConverges f a) : RealConverges (fun t=>f (τ t)) a :=
    convergence_after_common_tail _ _ (convergence_after_common_tail _ _ (sh _ _ h) JA) J
  let y := fun t i=>orthogonalResidual (V t) (hind t) (X t i)
  have runy t i : orthogonalResidual (E' t) (hE' t) (X' t i)=Q.run (y (t+U₀) i) :=
    fixed_map_preserves_residual Q _ _ _
  have pullL (f : Nat→Fin (n+2)→R) (v : Fin (n+2)→R) (h : ∀ j,RealConverges (fun t=>Q.run (f t) j) (Q.run v j)) j :
      RealConverges (fun t=>f t j) (v j) := by
    simpa only [fixed_orthogonal_pull_run] using fixed_orthogonal_pull_limits Q _ _ h j
  refine ⟨J,JA,U₀,α,LA,ρ,c,a0,a1,l0,bal,aL,?_,c0',rat,?_,?_,?_,?_⟩
  · intro t j
    apply congrFun (orthogonal_map_injective Q _ _ ?_) j
    rw [fixed_orthogonal_map_scale]
    have H := funext (line t)
    dsimp [E',E,hE',X'] at H
    rw [←fixed_orthogonal_map_coordinates,fixed_map_preserves_residual,fixed_map_preserves_residual] at H
    exact H
  · intro j
    refine pullL (fun t j=>w (τ t) ib*y (τ t) ib j) _ ?_ j
    intro k
    have pp := tail _ _ (proj ib k)
    have ee : (fun t=>w (τ t) ib*orthogonalResidual (fun l=>Q.run (V (τ t) l))
      (fixed_map_preserves_frame_independence Q _ (hind (τ t))) (Q.run (X (τ t) ib)) k)=
        (fun t=>Q.run (fun j=>w (τ t) ib*y (τ t) ib j) k) := by
      funext t
      rw [fixed_map_preserves_residual,fixed_orthogonal_map_scale]
    rwa [ee] at pp
  · intro r j
    refine pullL (fun t=>y (τ t) (ir r)) _ ?_ j
    intro k
    have H := fL r k
    have EE : (fun t=>orthogonalResidual (E' ((t+J)+JA)) (hE' ((t+J)+JA)) (X' ((t+J)+JA) (ir r)) k)=
      (fun t=>Q.run (y (τ t) (ir r)) k) := by funext t;exact congrFun (runy _ _) k
    rwa [EE] at H
  · intro r j
    exact pullL (fun t=>X (τ t) (ir r)) _ (xL r) j
  · intro r l
    have L := fd r l
    dsimp [v'] at L
    rwa [Q.dot_preserve] at L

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
