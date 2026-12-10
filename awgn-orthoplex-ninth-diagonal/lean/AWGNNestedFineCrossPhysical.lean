import AWGNNestedFiveSharpAssembly
import AWGNNestedRoomFiniteMass
import AWGNNestedMacroCrossDeficitDominates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

set_option maxHeartbeats 4500000 in
theorem nested_physical_fine_cross_owner_packets {a b d : Nat}
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin b→Fin d→R)
    (Θ : Nat→Fin a→R) (β : Nat→Fin b→R) (s κ u r : Nat→R) (K L Rlim : R)
    (Θp : ∀ t i,0<Θ t i) (βp : ∀ t i,0<β t i)
    (Θ1 : ∀ t,finSum (Θ t)=1) (β1 : ∀ t,finSum (β t)=1)
    (κp : ∀ t,0<κ t) (up : ∀ t,0<u t) (rp : ∀ t,0<r t) (RLp : 0<Rlim)
    (cap : ∀ t i j,dot (A t i) (B t j)≤K)
    (Dlim : RealConverges (fun t=>κ t*u t*(K-dot (coordinates (A t) (Θ t)) (coordinates (B t) (β t)))) L)
    (Rlim' : RealConverges (fun t=>κ t*r t/u t) Rlim)
    (roomA : ∀ i,RealConverges (fun t=>s t/(κ t*Θ t i)) 0)
    (roomB : ∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0) :
    ∀ i j,NestedDirectedSharpGauges s (fun t=>Θ t i) (fun t=>r t*β t j) (fun t=>K-dot (A t i) (B t j)) ∧
      NestedDirectedSharpGauges s (fun t=>r t*β t j) (fun t=>Θ t i) (fun t=>K-dot (B t j) (A t i)) := by
  obtain ⟨C,Cp,Cbd⟩ := nested_macro_atom_normalized_cross_bound A B Θ β κ u K L
    (fun t i=>le_of_lt (Θp t i)) (fun t i=>le_of_lt (βp t i)) Θ1 β1
    (fun t=>le_of_lt (κp t)) (fun t=>le_of_lt (up t)) cap Dlim
  let η := fun t=>1/κ t
  have ηp t := inverse_positive_of_positive _ (κp t)
  have E t : r t/(η t*u t)=κ t*r t/u t := by
    have J := div_mul_cancel (a:=1) (show κ t≠0 by have p:=κp t;grind only)
    have I := div_mul_cancel (a:=κ t*r t) (show u t≠0 by have p:=up t;grind only)
    have P := mul_pos (ηp t) (up t)
    have Y := div_mul_cancel (a:=r t) (show η t*u t≠0 by grind only)
    have K := div_mul_cancel (a:=1) (show η t*u t≠0 by grind only)
    have X := congrArg (fun x:R=>x*(1/(η t*u t))) (show
      (r t/(η t*u t))*(η t*u t)=(κ t*r t/u t)*(η t*u t) from
      calc
        _ = r t := Y
        _ = (κ t*r t)*η t := by dsimp [η] at *;grind only
        _ = _ := by grind only)
    grind only
  obtain ⟨lo,hi,lp,hp,l,h⟩ := nested_gauge_calibration_from_ratio r (fun t=>η t*u t) Rlim rp
    (fun t=>mul_pos (ηp t) (up t)) RLp (by simpa only [E] using Rlim')
  intro i j
  have Aeq t : η t*(κ t*Θ t i)=Θ t i := by
    have J := div_mul_cancel (a:=1) (show κ t≠0 by have p:=κp t;grind only)
    dsimp [η] at *
    grind only
  apply nested_sharp_gauges_both_orientations s (fun t=>Θ t i) (fun t=>r t*β t j)
    (fun t=>κ t*Θ t i) (fun t=>u t*β t j) η _ _ K 1 lo 1 hi C
    (fun t=>mul_pos (κp t) (Θp t i)) (fun t=>mul_pos (up t) (βp t j)) ηp
    (by grind only) lp (by grind only) (le_of_lt hp) ?_ ?_ ?_ ?_ ?_ ?_ (roomA i) (roomB j)
  · exact le_of_lt Cp
  · intro t;simpa only [Lean.Grind.Semiring.one_mul,Aeq] using (AwgnFieldToolkit.le_refl : Θ t i≤Θ t i)
  · intro t;simpa only [Lean.Grind.Semiring.one_mul,Aeq] using (AwgnFieldToolkit.le_refl : Θ t i≤Θ t i)
  · intro t
    have J := mul_le_mul_of_nonneg_right (l t) (le_of_lt (βp t j))
    grind only
  · intro t
    have J := mul_le_mul_of_nonneg_right (h t) (le_of_lt (βp t j))
    grind only
  · exact fun t=>Cbd t i j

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
