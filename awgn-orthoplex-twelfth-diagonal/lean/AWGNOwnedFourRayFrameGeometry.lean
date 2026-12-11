import AWGNOwnedFourRayGeometry
import AWGNFixedOrthogonalInverse
import AWGNOppositeProjectionPreparation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates basisVec finSum CoordinateIndependent)
open PlanarAux (score perp)

set_option maxHeartbeats 1600000 in
theorem owned_four_ray_geometry_original_frame {m f : Nat}
    (V : Nat→Fin m→Fin (m+2)→R)
    (hind : ∀ t,CoordinateIndependent (V t))
    (V0 : Fin m→Fin (m+2)→R)
    (ha : ∀ j k,RealConverges (fun t=>V t j k) (V0 j k))
    (O : Nat→Fin m→R) (H : R)
    (X : Nat→Fin (4+f)→Fin (m+2)→R)
    (w N : Nat→Fin (4+f)→R) (ω mass : Fin (4+f)→R) (s : Nat→R) (C : R)
    (n0 : ∀ t i,0≤N t i) (hsp : ∀ t,0≤s t) (c0 : 0≤C)
    (hw : ∀ t i,0<w t i) (hwL : ∀ i,RealConverges (fun t=>w t i) (ω i))
    (hshr : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (hhA : ∀ i : Fin 2,ω (triA (a:=2) (b:=2) (f:=f) i)=0)
    (hhB : ∀ i : Fin 2,ω (triB (a:=2) (b:=2) (f:=f) i)=0)
    (mpA : ∀ i : Fin 2,0<mass (triA (a:=2) (b:=2) (f:=f) i))
    (mpB : ∀ i : Fin 2,0<mass (triB (a:=2) (b:=2) (f:=f) i))
    (WN : ∀ i,RealConverges (fun t=>w t i*N t i) (mass i))
    (hfin : ∀ t r,w t (triF (a:=2) (b:=2) r)=1)
    (v : Fin (4+f)→Fin (m+2)→R)
    (hv : ∀ i j,RealConverges (fun t=>w t i*X t i j) (v i j))
    (cap : ∀ t i j,realAbs (axisDefect (V t) i j)≤H*(s t*O t i)*(s t*O t j))
    (mix : ∀ t l i,realAbs (dot (X t l) (V t i))≤C*(s t*O t i)*N t l)
    (shrO : ∀ i,RealConverges (fun t=>s t*O t i) 0)
    (hnzA : ∀ i : Fin 2,0<dot (v (triA (a:=2) (b:=2) (f:=f) i)) (v (triA (a:=2) (b:=2) (f:=f) i)))
    (hnzB : 0<dot (v (triB (a:=2) (b:=2) (f:=f) 0)) (v (triB (a:=2) (b:=2) (f:=f) 0)))
    (hopA : ∃ p q:R,0<p ∧ 0<q ∧ ∀ j,p*v (triA (a:=2) (b:=2) (f:=f) 0) j+q*v (triA (a:=2) (b:=2) (f:=f) 1) j=0)
    (hopB : ∃ p q:R,0<p ∧ 0<q ∧ ∀ j,p*v (triB (a:=2) (b:=2) (f:=f) 0) j+q*v (triB (a:=2) (b:=2) (f:=f) 1) j=0)
    (ort0 : dot (v (triA (a:=2) (b:=2) (f:=f) 0)) (v (triB (a:=2) (b:=2) (f:=f) 0))=0)
    (polA : ∀ i : Fin 2,∀ r : Fin f,dot (v (triA (a:=2) (b:=2) (f:=f) i)) (v (triF (a:=2) (b:=2) r))≤0)
    (polB : ∀ i : Fin 2,∀ r : Fin f,dot (v (triB (a:=2) (b:=2) (f:=f) i)) (v (triF (a:=2) (b:=2) r))≤0) :
    ∃ J U : Nat, ∃ (α β : Nat→Fin 2→R) (LA LB : Nat→R) (E F : Nat→Fin (m+2)→R) (e0 f0 : Fin (m+2)→R),
      let τ := fun t : Nat=>(t+J)+U
      let ia := triA (a:=2) (b:=2) (f:=f)
      let ib := triB (a:=2) (b:=2) (f:=f)
      let ir := triF (a:=2) (b:=2) (f:=f)
      let Y := fun t i=>orthogonalResidual (V t) (hind t) (X t i)
      let ar := fun t=>orthogonalResidual (V (τ t)) (hind (τ t)) (coordinates (fun i=>X (τ t) (ia i)) (α t))
      let br := fun t=>orthogonalResidual (V (τ t)) (hind (τ t)) (coordinates (fun i=>X (τ t) (ib i)) (β t))
      (∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧ (∀ t,0≤LA t) ∧
      (∀ t i,0≤β t i) ∧ (∀ t,finSum (β t)=1) ∧ (∀ t,0≤LB t) ∧
      (∀ t i,N (τ t) (ia i)≤LA t*α t i) ∧ (∀ t i,N (τ t) (ib i)≤LB t*β t i) ∧
      RealConverges (fun t=>(2*C*finSum (fun i=>α t i*N (τ t) (ia i)))*s (τ t)*s (τ t)*LA t) 0 ∧
      RealConverges (fun t=>(2*C*finSum (fun i=>β t i*N (τ t) (ib i)))*s (τ t)*s (τ t)*LB t) 0 ∧
      (∀ t,dot (ar t) (br t)=0) ∧
      (∀ t,∃ c:R,ar t=(fun j=>c*F t j)) ∧ (∀ t,∃ c:R,br t=(fun j=>c*E t j)) ∧
      (∀ j,RealConverges (fun t=>E t j) (e0 j)) ∧ (∀ j,RealConverges (fun t=>F t j) (f0 j)) ∧
      DivergesPositively (fun t=>α t 0*dot (E t) (Y (τ t) (ia 0))) ∧
      DivergesPositively (fun t=>β t 0*dot (F t) (Y (τ t) (ib 0))) ∧
      (∀ r j,RealConverges (fun t=>Y (τ t) (ir r) j) 0) ∧
      (∀ r j,RealConverges (fun t=>X (τ t) (ir r) j) 0) := by
  let ia := triA (a:=2) (b:=2) (f:=f)
  let ib := triB (a:=2) (b:=2) (f:=f)
  let ir := triF (a:=2) (b:=2) (f:=f)
  obtain ⟨Q,cQ,no,proj⟩ := opposite_canonical_projection_inputs V V0 hind ha s O H C shrO
    X w v (fun t i=>AwgnFieldToolkit.le_of_lt (hw t i)) hv N (fun i=>⟨mass i,WN i⟩) cap mix
  let E := fun t i=>Q.run (V t i)
  obtain ⟨U,HU⟩ := normal_head_eventually_trivial E cQ
  let E' := fun t=>E (t+U)
  let hE' := fun t=>fixed_map_preserves_frame_independence Q (V (t+U)) (hind (t+U))
  let X' := fun t i=>Q.run (X (t+U) i)
  let v' := fun i=>Q.run (v i)
  let z := fun i=>arbitraryOppositePoint (v' i)
  have hd i (j : Fin m) : v' i (Fin.castAdd 2 j)=0 := no i j
  have eq i j : score (z i) (z j)=dot (v i) (v j) := by
    unfold z v'
    rw [←arbitrary_opposite_point_score (no i),Q.dot_preserve]
  have dir (i k : Fin (4+f)) (h : ∃ p q:R,0<p ∧ 0<q ∧ ∀ j,p*v i j+q*v k j=0) :
      PlanarAux.OppositePlanarRays (z i) (z k) := by
    obtain ⟨p,q,hp,hq,h⟩ := h
    have I : vectorMix (v i) (v k) p q=fun _=>0 := funext h
    have J := Q.mix_preserve (v i) (v k) p q
    rw [I,fixed_orthogonal_map_zero] at J
    exact ⟨p,q,hp,hq,(congrFun J (Fin.natAdd m (0:Fin 2))).symm,
      (congrFun J (Fin.natAdd m (1:Fin 2))).symm⟩
  have nz i : ∃ j,v' (ia i) j≠0 := by
    classical
    by_cases h : ∃ j,v' (ia i) j≠0
    · exact h
    · have hzero j : v' (ia i) j=0 := by
        by_cases e : v' (ia i) j=0
        · exact e
        · exact False.elim (h ⟨j,e⟩)
      have D := Q.dot_preserve (v (ia i)) (v (ia i))
      change dot (v' (ia i)) (v' (ia i))=_ at D
      rw [show v' (ia i)=(fun _=>0) from funext hzero,AwgnFieldProjection.dot_zero_right] at D
      have I := hnzA i
      grind
  have ori : perp (z (ia 0)) (z (ib 0))≠0 := by
    have a : 0<score (z (ia 0)) (z (ia 0)) := by rw [eq]; exact hnzA 0
    have b : 0<score (z (ib 0)) (z (ib 0)) := by rw [eq]; exact hnzB
    have o : score (z (ia 0)) (z (ib 0))=0 := by rw [eq]; exact ort0
    intro h
    have J := PlanarAux.perpendicular_identity (z (ia 0)) (z (ib 0)) (z (ib 0))
    rw [h,o] at J
    have P := AwgnFieldToolkit.mul_pos a b
    grind only
  have sh (f : Nat→R) (a : R) (h : RealConverges f a) : RealConverges (fun t=>f (t+U)) a :=
    convergence_after_common_tail _ _ h U
  obtain ⟨J,α,β,LA,LB,G,I,g0,i0,a0,a1,la,b0,b1,lb,balA,balB,lA,lB,ob,lineA,lineB,lG,lI,
      ampA,ampB,pZ,xZ⟩ :=
    owned_four_ray_geometry E' hE' (fun t=>HU (t+U) (by omega)) (fun i k=>sh _ _ (cQ i k)) X'
      (fun t=>w (t+U)) (fun t=>N (t+U)) ω mass (fun t=>s (t+U)) C
      (fun t=>n0 (t+U)) (fun t=>hsp (t+U)) c0 (fun t=>hw (t+U))
      (fun i=>sh _ _ (hwL i)) (fun i=>sh _ _ (hshr i)) hhA hhB mpA mpB
      (fun i=>sh _ _ (WN i)) (fun t=>hfin (t+U)) v' hd
      (fun i j=>sh _ _ (proj i j)) (fun i j=>by
        simpa only [X',v',fixed_orthogonal_map_scale] using sh _ _ (Q.preserves_limits _ _ (hv i) j))
      nz (dir (ia 0) (ia 1) hopA) (dir (ib 0) (ib 1) hopB) ori
      (fun i j=>by rw [eq];exact polA i j) (fun i j=>by rw [eq];exact polB i j)
  let pull := fixedOrthogonalPull Q
  have rQ (t : Nat) (x : Fin (m+2)→R) :=
    fixed_map_preserves_residual Q (V t) (hind t) x
  have push (Z : Nat→Fin (m+2)→R) (j : Fin (m+2))
      (L : ∀ j,RealConverges (fun t=>Q.run (Z t) j) 0) :
      RealConverges (fun t=>Z t j) 0 := by
    have hh := fixed_orthogonal_pull_limits Q _ (fun _=>0) L j
    have zero : fixedOrthogonalPull Q (fun _=>0)=fun _=>0 := by
      have H := fixed_orthogonal_pull_run Q (fun _=>0)
      rwa [fixed_orthogonal_map_zero] at H
    simpa only [fixed_orthogonal_pull_run,zero] using hh
  refine ⟨J,U,α,β,LA,LB,(fun t=>pull (G t)),(fun t=>pull (I t)),pull g0,pull i0,
    a0,a1,la,b0,b1,lb,balA,balB,
    lA,lB,?_,?_,?_,
    fixed_orthogonal_pull_limits Q G g0 lG,fixed_orthogonal_pull_limits Q I i0 lI,?_,?_,?_,?_⟩
  · intro t
    have K := ob t
    dsimp [E',E,hE',X'] at K
    rw [←fixed_orthogonal_map_coordinates,rQ,←fixed_orthogonal_map_coordinates,rQ,Q.dot_preserve] at K
    exact K
  · intro t
    obtain ⟨c,H⟩ := lineA t
    refine ⟨c,orthogonal_map_injective Q _ _ ?_⟩
    rw [fixed_orthogonal_map_scale,fixed_orthogonal_run_pull]
    dsimp [E',E,hE',X'] at H
    rw [←fixed_orthogonal_map_coordinates,rQ] at H
    exact H
  · intro t
    obtain ⟨c,H⟩ := lineB t
    refine ⟨c,orthogonal_map_injective Q _ _ ?_⟩
    rw [fixed_orthogonal_map_scale,fixed_orthogonal_run_pull]
    dsimp [E',E,hE',X'] at H
    rw [←fixed_orthogonal_map_coordinates,rQ] at H
    exact H
  · have D : (fun t=>α t 0*dot (G t) (orthogonalResidual (E' (t+J)) (hE' (t+J)) (X' (t+J) (ia 0)))) =
      (fun t=>α t 0*dot (pull (G t)) (orthogonalResidual (V ((t+J)+U)) (hind ((t+J)+U)) (X ((t+J)+U) (ia 0)))) := by
      funext t
      dsimp [E',E,hE',X',pull]
      rw [rQ,←fixed_orthogonal_run_pull Q (G t),Q.dot_preserve]
      rw [fixed_orthogonal_pull_run]
    rwa [←D]
  · have D : (fun t=>β t 0*dot (I t) (orthogonalResidual (E' (t+J)) (hE' (t+J)) (X' (t+J) (ib 0)))) =
      (fun t=>β t 0*dot (pull (I t)) (orthogonalResidual (V ((t+J)+U)) (hind ((t+J)+U)) (X ((t+J)+U) (ib 0)))) := by
      funext t
      dsimp [E',E,hE',X',pull]
      rw [rQ,←fixed_orthogonal_run_pull Q (I t),Q.dot_preserve]
      rw [fixed_orthogonal_pull_run]
    rwa [←D]
  · intro r j
    apply push
    intro k
    have HH := pZ r k
    have ee : (fun t=>orthogonalResidual (E' (t+J)) (hE' (t+J)) (X' (t+J) (ir r)) k)=
        (fun t=>Q.run (orthogonalResidual (V (t+J+U)) (hind (t+J+U)) (X (t+J+U) (ir r))) k) := by
      funext t
      exact congrFun (rQ (t+J+U) (X (t+J+U) (ir r))) k
    rwa [←ee]
  · intro r j
    apply push
    exact xZ r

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
