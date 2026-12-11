import AWGNDualSimplexSingletonConvexify
import AWGNDualSimplexSquareSolve
import AWGNDualSimplexConvexify
import AWGNTriangleSingletonReferenceBasis
import AWGNTriangleSingletonNormalSolve

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates dot dot_comm finSum CoordinateIndependent basisVec joinVectors)

set_option maxHeartbeats 3100000 in
theorem rotated_dual_simplex_singleton_solve {n p q : Nat}
    (W : Nat→Fin n→Fin (n+((p+q)+2))→R) (W0 : Fin n→Fin (n+((p+q)+2))→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Wo : ∀ i,dot (W0 i) (W0 i)=1) (Woo : ∀ i j,i≠j→dot (W0 i) (W0 j)=0)
    (A : Nat→Fin (p+1)→Fin (n+((p+q)+2))→R) (B : Nat→Fin (q+1)→Fin (n+((p+q)+2))→R)
    (an : ∀ t i j,dot (W t j) (A t i)=0) (bn : ∀ t i j,dot (W t j) (B t i)=0)
    (α uA : Nat→Fin (p+1)→R) (β uB : Nat→Fin (q+1)→R) (w u : Nat→R)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i) (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (eA : Fin p→Fin (n+((p+q)+2))→R) (eB : Fin q→Fin (n+((p+q)+2))→R)
    (Y : Nat→Fin (n+((p+q)+2))→R) (v : Nat→R) (vp : ∀ t,0<v t)
    (yn : ∀ t j,dot (W t j) (Y t)=0)
    (x y z : Fin (n+((p+q)+2))→R) (c d : R) (cp : 0<c) (dp : 0<d)
    (ant : ∀ j,x j= -(c*y j+d*z j))
    (zL : ∀ j,RealConverges (fun t=>v t*Y t j) (z j))
    (aL : ∀ i : Fin p,∀ j,RealConverges (fun t=>uA t i.succ*A t i.succ j) (eA i j))
    (bL : ∀ i : Fin q,∀ j,RealConverges (fun t=>uB t i.succ*B t i.succ j) (eB i j))
    (xL : ∀ j,RealConverges (fun t=>w t*coordinates (A t) (α t) j) (x j))
    (yL : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (y j))
    (aRate : ∀ i,RealConverges (fun t=>uA t i/(w t*α t i)) 0)
    (bRate : ∀ i,RealConverges (fun t=>uB t i/(u t*β t i)) 0)
    (ind : CoordinateIndependent (Fin.cases y (Fin.cases z (joinVectors eA eB))))
    (norm : ∀ i j,dot (W0 j) (Fin.cases y (Fin.cases z (joinVectors eA eB)) i)=0) :
    ∃ J : Nat,∃ Θ : Nat→Fin (p+1)→R,∃ Γ : Nat→Fin (q+1)→R,∃ lam mu nu : Nat→R,
      (∀ t,0<lam t ∧ 0<mu t ∧ 0<nu t ∧ lam t+mu t+nu t=1) ∧
      RealConverges (fun t=>w (t+J)*(mu t/lam t)/u (t+J)) c ∧
      RealConverges (fun t=>w (t+J)*(nu t/lam t)/v (t+J)) d ∧
      (∀ t,finSum (Θ t)=lam t ∧ finSum (Γ t)=mu t) ∧
      (∀ t i,0<Θ t i ∧ lam t*α (t+J) i≤2*Θ t i ∧ Θ t i≤2*(lam t*α (t+J) i)) ∧
      (∀ t i,0<Γ t i ∧ mu t*β (t+J) i≤2*Γ t i ∧ Γ t i≤2*(mu t*β (t+J) i)) ∧
      ∀ t j,coordinates (A (t+J)) (Θ t) j+coordinates (B (t+J)) (Γ t) j+nu t*Y (t+J) j=0 := by
  obtain ⟨Rot,rot⟩ := orthonormal_axes_can_be_canonical W0 Wo Woo
  let T := fun v=>normalTail (Rot.run v)
  let Aa := fun t i=>T (A t i)
  let Bb := fun t i=>T (B t i)
  have aa i j : RealConverges (fun t=>uA t i.succ*Aa t i.succ j) (T (eA i) j) := by
    have H := Rot.preserves_limits _ _ (aL i) (Fin.natAdd n j)
    simpa only [Aa,T,normalTail,fixed_orthogonal_map_scale] using H
  have bb i j : RealConverges (fun t=>uB t i.succ*Bb t i.succ j) (T (eB i) j) := by
    have H := Rot.preserves_limits _ _ (bL i) (Fin.natAdd n j)
    simpa only [Bb,T,normalTail,fixed_orthogonal_map_scale] using H
  have Cx j : RealConverges (fun t=>w t*coordinates (Aa t) (α t) j) (T x j) := by
    have H := Rot.preserves_limits _ _ xL (Fin.natAdd n j)
    have E : (fun t=>Rot.run (fun l=>w t*coordinates (A t) (α t) l) (Fin.natAdd n j))=
        (fun t=>w t*coordinates (Aa t) (α t) j) := by
      funext t
      rw [fixed_orthogonal_map_scale,fixed_orthogonal_map_coordinates]
      rfl
    rw [E] at H
    exact H
  have Cy j : RealConverges (fun t=>u t*coordinates (Bb t) (β t) j) (T y j) := by
    have H := Rot.preserves_limits _ _ yL (Fin.natAdd n j)
    have E : (fun t=>Rot.run (fun l=>u t*coordinates (B t) (β t) l) (Fin.natAdd n j))=
        (fun t=>u t*coordinates (Bb t) (β t) j) := by
      funext t
      rw [fixed_orthogonal_map_scale,fixed_orthogonal_map_coordinates]
      rfl
    rw [E] at H
    exact H
  let Yy := fun t=>T (Y t)
  have Cz j : RealConverges (fun t=>v t*Yy t j) (T z j) := by
    have H := Rot.preserves_limits _ _ zL (Fin.natAdd n j)
    simpa only [Yy,T,normalTail,fixed_orthogonal_map_scale] using H
  have add (x y : Fin (n+((p+q)+2))→R) :
      Rot.run (fun j=>x j+y j)=(fun j=>Rot.run x j+Rot.run y j) := by
    have E : (fun j=>x j+y j)=vectorMix x y 1 1 := by funext j;unfold vectorMix;grind only
    rw [E,Rot.mix_preserve]
    funext j;unfold vectorMix;grind only
  have anti j : T x j= -(c*T y j+d*T z j) := by
    have E : x=(fun j=>(-c)*y j+(-d)*z j) := by funext j;rw [ant];grind only
    unfold T
    rw [E,add]
    unfold normalTail
    rw [fixed_orthogonal_map_scale,fixed_orthogonal_map_scale]
    grind only
  have Ii : CoordinateIndependent (Fin.cases (T y) (Fin.cases (T z) (joinVectors (fun i=>T (eA i)) (fun i=>T (eB i))))) := by
    have R := normal_tail_compresses_independence W0 Rot rot (Fin.cases y (Fin.cases z (joinVectors eA eB))) ind norm
    have E : (fun i=>T (Fin.cases y (Fin.cases z (joinVectors eA eB)) i))=
        Fin.cases (T y) (Fin.cases (T z) (joinVectors (fun i=>T (eA i)) (fun i=>T (eB i)))) := by
      funext i
      refine Fin.cases rfl (fun i=>?_) i
      refine Fin.cases rfl (fun i=>?_) i
      refine Fin.addCases (fun i=>?_) (fun i=>?_) i <;>
      simp only [Fin.cases_succ,joinVectors,Fin.addCases_left,Fin.addCases_right]
    rwa [←E]
  obtain ⟨J,θ,γ,r,s,rp,sp,rl,sl,abox,bbox,al,bl,zero⟩ := dual_simplex_singleton_square_solve
    Aa Bb α uA β uB w u ap bp am bm wp up (fun i=>T (eA i)) (fun i=>T (eB i))
    Yy v vp (T x) (T y) (T z) c d cp dp anti Cz aa bb Cx Cy aRate bRate Ii
  obtain ⟨Θ,Γ,lam,mu,nu,lp,ratio,ratioC,mass,aCmp,bCmp,zz⟩ := dual_simplex_singleton_convexify
    (fun t=>Aa (t+J)) (fun t=>Bb (t+J)) (fun t=>Yy (t+J)) (fun t=>α (t+J)) θ (fun t=>β (t+J)) γ
    (fun t=>w (t+J)) (fun t=>u (t+J)) (fun t=>v (t+J)) r s c d
    (fun t=>ap _) (fun t=>bp _) (fun t=>am _) (fun t=>bm _) rp sp rl sl abox bbox al bl zero
  let Wc := fun t i=>Rot.run (W t i)
  have Wcl i j : RealConverges (fun t=>Wc t i j) (basisVec (Fin.castAdd ((p+q)+2) i) j) := by
    rw [←rot i]
    exact Rot.preserves_limits _ _ (WL i) j
  obtain ⟨M,head⟩ := normal_head_eventually_trivial Wc Wcl
  let K := M+J
  have Eq t : t+M+J=t+K := Nat.add_assoc ..
  refine ⟨K,fun t=>Θ (t+M),fun t=>Γ (t+M),fun t=>lam (t+M),fun t=>mu (t+M),fun t=>nu (t+M),
    fun t=>lp _,?_,?_,fun t=>mass _,fun t i=>?_,fun t i=>?_,?_⟩
  · have H := convergence_after_common_tail _ _ ratio M
    simpa only [Eq] using H
  · have H := convergence_after_common_tail _ _ ratioC M
    simpa only [Eq] using H
  · rw [←Eq];exact aCmp (t+M) i
  · rw [←Eq];exact bCmp (t+M) i
  · intro t j
    rw [←Eq]
    let a := coordinates (A (t+M+J)) (Θ (t+M))
    let b := coordinates (B (t+M+J)) (Γ (t+M))
    let C := fun l=>nu (t+M)*Y (t+M+J) l
    let X := fun l=>a l+b l+C l
    have mix : Rot.run X=(fun l=>Rot.run a l+Rot.run b l+Rot.run C l) := by
      unfold X
      rw [add,add]
    have XR : Rot.run X=(fun _=>0) := by
      apply normal_graph_same_tail (Wc (t+M+J)) (head _ (by omega))
      · intro i
        unfold Wc
        rw [Rot.dot_preserve,dot_comm,dot_add_left_real,dot_add_left_real,dot_comm a,dot_comm b,dot_comm C]
        have ax : dot (W (t+M+J) i) a=0 := by
          unfold a
          rw [AwgnFieldProjection.dot_coordinates]
          simp only [an,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
        have bx : dot (W (t+M+J) i) b=0 := by
          unfold b
          rw [AwgnFieldProjection.dot_coordinates]
          simp only [bn,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
        have cx : dot (W (t+M+J) i) C=0 := by
          unfold C
          rw [dot_scale_right_real,yn,AwgnFieldToolkit.mul_zero]
        rw [ax,bx,cx,AwgnFieldToolkit.zero_add,AwgnFieldToolkit.zero_add]
      · intro i;rw [AwgnFieldProjection.dot_zero_right]
      · funext i
        have E := zz (t+M) i
        change Rot.run X (Fin.natAdd n i)=0
        rw [mix]
        unfold a b C
        rw [fixed_orthogonal_map_coordinates,fixed_orthogonal_map_coordinates,fixed_orthogonal_map_scale]
        exact E
    have H := orthogonal_map_injective Rot (x:=X) (y:=fun _=>0) (by rw [XR,fixed_orthogonal_map_zero])
    exact congrFun H j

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
