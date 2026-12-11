import AWGNPairRegularSupportOwnerMaps
import AWGNRegularMultistageSharpTransport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

set_option maxHeartbeats 4600000 in
theorem pair_regular_prior_active_gauge_rooms {r b : Nat}
    (S : Fin r→Fin b) (s w : Nat→R) (α α' : Nat→Fin 2→R) (β : Nat→Fin b→R)
    (z : Nat→Fin b→R) (D : Fin r→R)
    (s0 : ∀ t,0≤s t) (wp : ∀ t,0<w t) (zp : ∀ t i,0<z t i)
    (ap : ∀ t i,0<α t i) (ap' : ∀ t i,0<α' t i) (bp : ∀ t i,0<β t (S i)) (Dp : ∀ i,0<D i)
    (lo : ∀ t i,α t i≤2*α' t i)
    (Nc : ∀ t,0<finSum (pairRegularSites (α' t) (β t)))
    (roomA : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (roomB : ∀ i,RealConverges (fun t=>s t/z t i) 0)
    (cal : ∀ i,RealConverges (fun t=>w t*β t (S i)/z t (S i)) (D i)) :
    let N := fun t=>finSum (pairRegularSites (α' t) (β t))
    let g := fun t=>w t*N t
    let η := fun t i=>pairRegularSites (α' t) (β t) (pairSupportIn S i)/N t
    (∀ t i,0<η t i) ∧ ∀ i,RealConverges (fun t=>s t/(g t*η t i)) 0 := by
  intro N g η
  have rawp t i : 0<pairRegularSites (α' t) (β t) (pairSupportIn S i) := by
    refine Fin.addCases (motive:=fun i=>0<pairRegularSites (α' t) (β t) (pairSupportIn S i)) ?_ ?_ i
    · intro i
      change 0<pairRegularSites (α' t) (β t) (pairSupportIn S (pairRegularA i))
      simpa only [pair_support_in_left,pairRegular_A] using ap' t i
    · intro i
      change 0<pairRegularSites (α' t) (β t) (pairSupportIn S (pairRegularB i))
      simpa only [pair_support_in_right,pairRegular_B] using bp t i
  have eq t i : g t*η t i=w t*pairRegularSites (α' t) (β t) (pairSupportIn S i) := by
    have D := div_mul_cancel (a:=pairRegularSites (α' t) (β t) (pairSupportIn S i))
      (show N t≠0 by have P:=Nc t;grind only)
    dsimp only [g,η]
    grind only
  have baseA i : RealConverges (fun t=>s t/(w t*α' t i)) 0 := by
    apply nested_room_from_pointwise_comparison s (fun t=>w t*α t i) (fun t=>w t*α' t i) 2 s0
      (fun t=>mul_pos (wp t) (ap t i)) (fun t=>mul_pos (wp t) (ap' t i)) (by grind only) ?_ (roomA i)
    intro t
    have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (lo t i) (le_of_lt (wp t))
    grind only
  have baseB i : RealConverges (fun t=>s t/(w t*β t (S i))) 0 := by
    obtain ⟨L,H,Lp,_,lb,_⟩ := nested_gauge_calibration_from_ratio (fun t=>w t*β t (S i)) (fun t=>z t (S i))
      (D i) (fun t=>mul_pos (wp t) (bp t i)) (fun t=>zp t (S i)) (Dp i) (cal i)
    have Ip := inverse_positive_of_positive _ Lp
    apply nested_room_from_pointwise_comparison s (fun t=>z t (S i)) (fun t=>w t*β t (S i)) (1/L) s0
      (fun t=>zp t (S i)) (fun t=>mul_pos (wp t) (bp t i)) (le_of_lt Ip) ?_ (roomB (S i))
    intro t
    have E := div_mul_cancel (a:=1) (show L≠0 by grind only)
    have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (lb t) (le_of_lt Ip)
    grind only
  refine ⟨fun t i=>(dual_positive_quantities_nonzero _ _ (rawp t i) (Nc t)).2.2.2,?_⟩
  intro i
  simp only [eq]
  refine Fin.addCases (motive:=fun i=>RealConverges
    (fun t=>s t/(w t*pairRegularSites (α' t) (β t) (pairSupportIn S i))) 0) ?_ ?_ i
  · intro i
    change RealConverges (fun t=>s t/(w t*pairRegularSites (α' t) (β t) (pairSupportIn S (pairRegularA i)))) 0
    simpa only [pair_support_in_left,pairRegular_A] using baseA i
  · intro i
    change RealConverges (fun t=>s t/(w t*pairRegularSites (α' t) (β t) (pairSupportIn S (pairRegularB i)))) 0
    simpa only [pair_support_in_right,pairRegular_B] using baseB i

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
