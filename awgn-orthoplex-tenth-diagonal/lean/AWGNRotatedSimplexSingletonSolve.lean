import AWGNSimplexSingletonNormalSolve
import AWGNSimplexAdjustedConvexWeights
import AWGNSimplexSingletonReferenceBasis
import AWGNTriangleSingletonNormalSolve
import AWGNTriangleSingletonReferenceBasis
import AWGNTriangleAdjustedConvexWeights

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent basisVec)

set_option maxHeartbeats 2400000 in
/-- An exact balancing packet in the original owner-frame coordinates. -/
theorem rotated_simplex_singleton_solve {n h : Nat}
    (W : Nat→Fin n→Fin (n+(h+1))→R) (W0 : Fin n→Fin (n+(h+1))→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Wo : ∀ i,dot (W0 i) (W0 i)=1) (Woo : ∀ i j,i≠j→dot (W0 i) (W0 j)=0)
    (A : Nat→Fin (h+1)→Fin (n+(h+1))→R) (B : Nat→Fin (n+(h+1))→R)
    (an : ∀ t i k,dot (A t i) (W t k)=0) (bn : ∀ t k,dot (B t) (W t k)=0)
    (α u : Nat→Fin (h+1)→R) (w z : Nat→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (up : ∀ t i,0<u t i) (wp : ∀ t,0<w t) (zp : ∀ t,0<z t)
    (a : Fin h→Fin (n+(h+1))→R) (b m : Fin (n+(h+1))→R) (c : R)
    (al : ∀ i : Fin h,∀ j,RealConverges (fun t=>u t i.succ*A t i.succ j) (a i j))
    (bl : ∀ j,RealConverges (fun t=>z t*B t j) (b j))
    (ml : ∀ j,RealConverges (fun t=>w t*coordinates (A t) (α t) j) (m j))
    (small : ∀ i,RealConverges (fun t=>u t i/(w t*α t i)) 0)
    (hi : CoordinateIndependent a) (bpos : 0<dot b b) (ba : ∀ i,dot b (a i)=0)
    (aN : ∀ i j,dot (W0 j) (a i)=0) (bN : ∀ j,dot (W0 j) b=0)
    (cp : 0<c) (opp : ∀ j,m j= -(c*b j)) :
    ∃ J : Nat, ∃ θ : Nat→Fin (h+1)→R, ∃ lam mu : Nat→R,
      (∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1) ∧
      RealConverges (fun t=>w (t+J)*(mu t/lam t)/z (t+J)) c ∧
      (∀ t,finSum (θ t)=lam t) ∧
      (∀ t i,0<θ t i ∧ lam t*α (t+J) i≤2*θ t i ∧ θ t i≤2*lam t*α (t+J) i) ∧
      ∀ t j,coordinates (A (t+J)) (θ t) j+mu t*B (t+J) j=0 := by
  obtain ⟨Rot,rot⟩ := orthonormal_axes_can_be_canonical W0 Wo Woo
  let E := fun t i=>Rot.run (W t i)
  let A' := fun t i=>Rot.run (A t i)
  let B' := fun t=>Rot.run (B t)
  have EL i j : RealConverges (fun t=>E t i j) (basisVec (Fin.castAdd (h+1) i) j) := by
    rw [←rot i]
    exact Rot.preserves_limits _ _ (WL i) j
  obtain ⟨J,jump⟩ := normal_head_eventually_trivial E EL
  have JL (X : Nat→R) (x : R) (H : RealConverges X x) := convergence_after_common_tail X x H J
  have ac i j : RealConverges (fun t=>u t i.succ*normalTail (A' t i.succ) j)
      (normalTail (Rot.run (a i)) j) := by
    have H := Rot.preserves_limits _ _ (al i) (Fin.natAdd n j)
    simpa only [A',B',normalTail,fixed_orthogonal_map_scale] using H
  have bc j : RealConverges (fun t=>z t*normalTail (B' t) j) (normalTail (Rot.run b) j) := by
    have H := Rot.preserves_limits _ _ bl (Fin.natAdd n j)
    simpa only [A',B',normalTail,fixed_orthogonal_map_scale] using H
  have mc j : RealConverges (fun t=>w t*normalTail (coordinates (A' t) (α t)) j)
      (normalTail (Rot.run m) j) := by
    have H := Rot.preserves_limits _ _ ml (Fin.natAdd n j)
    simpa only [A',normalTail,fixed_orthogonal_map_scale,fixed_orthogonal_map_coordinates] using H
  have ind : CoordinateIndependent (Fin.cases (normalTail (Rot.run b)) (fun i=>normalTail (Rot.run (a i)))) := by
    have H := normal_tail_compresses_independence W0 Rot rot (Fin.cases b a)
      (append_singleton_orthogonal_basis_general a b hi bpos ba) (fun i=>Fin.cases bN aN i)
    have eq : (fun i=>normalTail (Rot.run (Fin.cases b a i)))=
        Fin.cases (normalTail (Rot.run b)) (fun i=>normalTail (Rot.run (a i))) :=
      funext (fun i=>Fin.cases rfl (fun _=>rfl) i)
    rwa [eq] at H
  have op j : normalTail (Rot.run m) j= -(c*normalTail (Rot.run b) j) := by
    have Z : m=(fun j=>(-c)*b j) := by funext j;rw [opp];grind only
    rw [Z,fixed_orthogonal_map_scale]
    dsimp [normalTail]
    grind only
  obtain ⟨K,δ,θ,r,dl,rp,rl,t0,tS,box,H⟩ := simplex_singleton_normal_solve (fun t=>E (t+J))
    (fun t=>jump _ (Nat.le_add_left ..)) (fun t=>A' (t+J)) (fun t=>B' (t+J))
    (fun t i k=>by dsimp [A',E];rw [Rot.dot_preserve];exact an _ _ _)
    (fun t k=>by dsimp [B',E];rw [Rot.dot_preserve];exact bn _ _)
    (fun t=>α (t+J)) (fun t=>u (t+J)) (fun t=>w (t+J)) (fun t=>z (t+J))
    (fun t=>ap _) (fun t=>up _) (fun t=>wp _) (fun t=>zp _)
    (fun i=>normalTail (Rot.run (a i))) (normalTail (Rot.run b)) (normalTail (Rot.run m)) c
    (fun i j=>JL _ _ (ac i j)) (fun j=>JL _ _ (bc j)) (fun j=>JL _ _ (mc j))
    (fun i=>JL _ _ (small i)) ind cp op
  let T := K+J
  have eq t : t+K+J=t+T := Nat.add_assoc ..
  simp only [eq] at rl t0 tS box H
  have shift (X : Nat→R) (x : R) (H : RealConverges X x) := convergence_after_common_tail X x H T
  have mass := simplex_adjusted_source_mass_limit (fun t=>α (t+T)) θ (fun t=>u (t+T)) δ (fun t=>w (t+T))
    (fun t=>am _) (fun t=>ap _) (fun t=>wp _) dl (fun i=>shift _ _ (small i)) t0 tS
  obtain ⟨pos,sum',dom,ratio⟩ := simplex_adjusted_convex_weights (fun t=>α (t+T)) θ (fun t=>w (t+T)) (fun t=>z (t+T)) r c
    (fun t=>ap _) (fun t=>am _) rp rl box mass
  let total := fun t=>finSum (θ t)+r t
  let Θ := fun t i=>θ t i/total t
  let lam := fun t=>finSum (θ t)/total t
  let mu := fun t=>r t/total t
  refine ⟨T,Θ,lam,mu,fun t=>⟨(pos t).2.1,(pos t).2.2.1,(pos t).2.2.2⟩,ratio,sum',dom,?_⟩
  intro t j
  let x := fun j=>coordinates (A (t+T)) (θ t) j+r t*B (t+T) j
  have Z : Rot.run x=(fun _=>0) := by
    have eq : x=vectorMix (coordinates (A (t+T)) (θ t)) (B (t+T)) 1 (r t) := by
      funext j;unfold x vectorMix;grind only
    rw [eq,Rot.mix_preserve,fixed_orthogonal_map_coordinates]
    funext j
    have H := H t j
    unfold vectorMix
    rw [Lean.Grind.Semiring.one_mul]
    exact H
  have h : x=(fun _=>0) := orthogonal_map_injective Rot x (fun _=>0) (by rw [Z,fixed_orthogonal_map_zero])
  have X := congrFun h j
  have den : total t≠0 := by have H:=(pos t).1;grind only
  have mW := AwgnFieldToolkit.div_mul_cancel (a:=r t) den
  have inv := AwgnFieldToolkit.div_mul_cancel (a:=1) den
  have E : Θ t=(fun i=>(1/total t)*θ t i) := by funext i;unfold Θ;grind only
  rw [E]
  have V : coordinates (A (t+T)) (fun i=>(1/total t)*θ t i) j=
      (1/total t)*coordinates (A (t+T)) (θ t) j := by
    unfold coordinates
    rw [←AwgnFieldProjection.finSum_scale]
    apply congrArg finSum
    funext i;grind only
  rw [V]
  have H := congrArg (fun y:R=>y*(1/total t)) X
  dsimp [x,mu] at *
  grind only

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
