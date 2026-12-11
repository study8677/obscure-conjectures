import AWGNPairRegularMaskedNormalization

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel)

set_option maxHeartbeats 2000000 in
theorem virtual_regular_profile_vanish {b : Nat}
    (s w : Nat→R) (z Ns β : Nat→Fin b→R) (J : Nat→R) (c : Fin b→R)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (zp : ∀ t i,0<z t i)
    (N0 : ∀ t i,0≤Ns t i) (β0 : ∀ t i,0≤β t i)
    (Jp : ∀ t,0<J t) (JL : ∀ t,(1/2:R)≤J t)
    (prof : ∀ t i,z t i*Ns t i=1)
    (sw : RealConverges (fun t=>s t/w t) 0)
    (bL : ∀ i,RealConverges (fun t=>w t*β t i/z t i) (c i)) :
    ∀ i,RealConverges (fun t=>s t*Ns t i*(β t i/J t)) 0 := by
  intro i
  apply pair_regular_virtual_weighted_profile_limit s (fun t=>Ns t i) (fun t=>β t i) J
    (fun t=>le_of_lt (sp t)) (fun t=>N0 t i) (fun t=>β0 t i) Jp JL
  have L := limit_mul _ _ _ _ sw (bL i)
  rw [AwgnFieldToolkit.zero_mul] at L
  have eq t : (s t/w t)*(w t*β t i/z t i)=s t*Ns t i*β t i := by
    have Q := prof t i
    have zN : z t i≠0 := by have P:=zp t i;grind only
    have wN : w t≠0 := by have P:=wp t;grind only
    have D := div_mul_cancel (a:=s t) wN
    have H := div_mul_cancel (a:=w t*β t i) zN
    have I := div_mul_cancel (a:=1) zN
    have J := congrArg (fun x:R=>x*(1/z t i)) Q
    grind only
  simpa only [eq] using L

set_option maxHeartbeats 1700000 in
theorem virtual_regular_free_room_smaller_total
    (s M N v : Nat→R) (sp : ∀ t,0<s t)
    (Np : ∀ t,0<N t) (vp : ∀ t,0<v t) (bound : ∀ t,N t≤M t)
    (room : RealConverges (fun t=>s t*M t/v t) 0) :
    RealConverges (fun t=>s t*N t/v t) 0 := by
  apply scaled_bound_limit_zero _ _ room
  · intro t
    exact frame_div_nonnegative _ _ (le_of_lt (mul_pos (sp t) (Np t))) (vp t)
  · intro t
    have P := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (bound t) (le_of_lt (sp t))
    have Q := AwgnFieldToolkit.mul_le_mul_of_nonneg_right P (le_of_lt (inverse_positive_of_positive _ (vp t)))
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
