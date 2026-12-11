import AWGNEighthNestedPairSingletonExactBalance
import AWGNNestedHistoricalRoom
import AWGNNestedFiveAtomNormalization
import AWGNNormalizedPhysicalPairPacket

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt div_mul_cancel)

set_option maxHeartbeats 7500000 in
theorem eighth_nested_physical_five_blend {n : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (WI : CoordinateIndependent W0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (A B : Nat→Fin 2→Fin (n+4)→R) (D : Nat→Fin (n+4)→R)
    (α β Θ : Nat→Fin 2→R) (s w u lam μ κ z : Nat→R)
    (a b c p q x : Fin (n+4)→R)
    (af : ∀ t i,0<Θ t i)
    (lamp : ∀ t,0<lam t) (μp : ∀ t,0<μ t) (kp : ∀ t,0<κ t) (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (zp : ∀ t,0<z t)
    (cmp : ∀ t i,lam t*α t i≤2*Θ t i) (tm : ∀ t,finSum (Θ t)+μ t=1) (bm : ∀ t,finSum (β t)=1)
    (E : Fin 4→Fin (n+4)→R) (EI : CoordinateIndependent E)
    (cross : ∀ i j,dot (W0 i) (E j)=0)
    (eA : ∀ j,E 0 j=a j/dot a a) (eD : E 1=c)
    (eB : ∀ j,E 2 j=b j/dot b b) (eQ : E 3=q)
    (xP : 0<dot x x) (anti : ∃ r:R,0<r ∧ ∀ j,x j= -(r*q j))
    (PA : normalizedPhysicalPairPacket W hW A s α w a p)
    (PB : normalizedPhysicalPairPacket W hW B s β u b q)
    (dL : ∀ j,RealConverges (fun t=>z t*orthogonalResidual (W t) (hW t) (D t) j) (c j))
    (firstRatio : ∃ r:R,0<r ∧ RealConverges (fun t=>(w t/lam t)*μ t/z t) r) :
    let MA := fun t j=>coordinates (A t) (Θ t) j+μ t*D t j
    let MP := fun t=>orthogonalResidual (W t) (hW t) (MA t)
    (∀ j,RealConverges (fun t=>κ t*MP t j) (x j)) →
    (∀ j,RealConverges (fun t=>(w t/lam t)*MP t j) 0) →
    ∃ J : Nat,∃ Θ' β' : Nat→Fin 2→R,∃ μ' r : Nat→R,∃ θ : Nat→Fin 5→R,
      (∀ t,0<r t) ∧ (∃ c:R,0<c ∧ RealConverges (fun t=>κ (t+J)*r t/u (t+J)) c) ∧
      (∀ t i,0<Θ' t i ∧ Θ (t+J) i≤2*Θ' t i ∧ Θ' t i≤2*Θ (t+J) i) ∧
      (∀ t,0<μ' t ∧ μ (t+J)≤2*μ' t ∧ μ' t≤2*μ (t+J)) ∧
      (∀ t i,0<β' t i ∧ r t*β (t+J) i≤2*β' t i ∧ β' t i≤2*(r t*β (t+J) i)) ∧
      (∀ t,1+r t≤2*finSum (exteriorSites (Θ' t) (β' t) (μ' t)) ∧
        finSum (exteriorSites (Θ' t) (β' t) (μ' t))≤2*(1+r t)) ∧
      (∀ t i,θ t i=exteriorSites (Θ' t) (β' t) (μ' t) i/finSum (exteriorSites (Θ' t) (β' t) (μ' t))) ∧
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ t j,orthogonalResidual (W (t+J)) (hW (t+J))
        (coordinates (exteriorSites (A (t+J)) (B (t+J)) (D (t+J))) (θ t)) j=0) := by
  intro MA MP xL first
  obtain ⟨app,_,_,_,da,dap,daL,daR⟩ := PA
  obtain ⟨βp,qL,_,_,db,dbp,dbL,dbR⟩ := PB
  obtain ⟨r,rp,rL⟩ := firstRatio
  obtain ⟨c',cp',anti'⟩ := anti
  let YA := fun t i=>orthogonalResidual (W t) (hW t) (A t i)
  let YB := fun t i=>orthogonalResidual (W t) (hW t) (B t i)
  let YD := fun t=>orthogonalResidual (W t) (hW t) (D t)
  have res t : MP t=(fun j=>coordinates (YA t) (Θ t) j+μ t*YD t j) := by
    dsimp only [MP,MA,YA,YD]
    rw [orthogonal_residual_add_vectors,weighted_projection_residual_commute,fixed_frame_residual_scale]
  have gp t : 0<w t/lam t := (dual_positive_quantities_nonzero _ _ (wp t) (lamp t)).2.2.2
  have roomA i := nested_old_pair_room_rebase w lam da (fun t=>α t i) (fun t=>Θ t i)
    wp lamp (fun t=>app t i) (fun t=>af t i) (fun t=>cmp t i) (daR i)
  have roomD := nested_old_singleton_room_rebase (fun t=>w t/lam t) μ z r gp μp zp rp rL
  obtain ⟨J,A',B',D',R',Rpos,RL,Ap,Dp,Bp,Z0⟩ :=
    eighth_nested_pair_singleton_exact_balance W W0 E WI EI cross WL YA YB YD Θ β μ κ u
      (fun t=>w t/lam t) da z db af βp μp kp up gp
      (fun t i j=>orthogonal_residual_spec _ _ _ _) (fun t i j=>orthogonal_residual_spec _ _ _ _)
      (fun t i=>orthogonal_residual_spec _ _ _ _)
      (fun j=>by rw [eA];exact daL j) (fun j=>by rw [eD];exact dL j)
      (fun j=>by rw [eB];exact dbL j) (fun j=>by rw [eQ];exact qL j) x c' cp' xP
      (fun j=>by rw [eQ];exact anti' j) roomA roomD dbR
      (fun j=>by simpa only [res] using xL j) (fun j=>by simpa only [res] using first j)
  let raw := fun t=>exteriorSites (A' t) (B' t) (D' t)
  let θ := fun t i=>raw t i/finSum (raw t)
  have pos t i : 0<raw t i := by
    refine exterior_sites_cases (fun i=>0<raw t i) ?_ ?_ ?_ i
    · intro i;simpa only [raw,exteriorSites_A] using (Ap t i).1
    · intro i;simpa only [raw,exteriorSites_B] using (Bp t i).1
    · simpa only [raw,exteriorSites_D] using (Dp t).1
  have norm t := nested_five_atom_normalize (W (t+J)) (hW (t+J))
    (exteriorSites (A (t+J)) (B (t+J)) (D (t+J))) (raw t) (pos t) (fun j=>?_ )
  · have M (t : Nat) : 1+R' t≤2*finSum (raw t) ∧ finSum (raw t)≤2*(1+R' t) :=
      nested_five_atom_weight_total_comparable _ _ _ _ _ _ _ (tm (t+J)) (bm (t+J))
        (fun i=>(Ap t i).2) (fun i=>(Bp t i).2) (Dp t).2
    exact ⟨J,A',B',D',R',θ,Rpos,⟨c',cp',RL⟩,Ap,Dp,Bp,M,fun _ _=>rfl,
      fun t=>(norm t).2.1,fun t=>(norm t).2.2.1,fun t=>(norm t).2.2.2⟩
  · have E : (fun i=>orthogonalResidual (W (t+J)) (hW (t+J))
        (exteriorSites (A (t+J)) (B (t+J)) (D (t+J)) i))=exteriorSites (YA (t+J)) (YB (t+J)) (YD (t+J)) := by
      funext i
      refine exterior_sites_cases (fun i=>orthogonalResidual (W (t+J)) (hW (t+J))
        (exteriorSites (A (t+J)) (B (t+J)) (D (t+J)) i)=exteriorSites (YA (t+J)) (YB (t+J)) (YD (t+J)) i) ?_ ?_ ?_ i
      · intro l;simp only [YA,exteriorSites_A]
      · intro l;simp only [YB,exteriorSites_B]
      · simp only [YD,exteriorSites_D]
    rw [E]
    dsimp only [raw]
    rw [exterior_sites_coordinates]
    have Q := Z0 t j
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
