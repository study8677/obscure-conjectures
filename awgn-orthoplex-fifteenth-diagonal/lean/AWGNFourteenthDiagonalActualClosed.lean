import AWGNFourteenthSaturatedFinalFinite
import AWGNFourteenthAfterHeightNineThreeCoversThreeGuards
import AWGNFourteenthSaturatedProfilesComplete

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (dot)

set_option maxHeartbeats 25000000 in
theorem fourteenth_diagonal_ordered_tangent_energy {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (r+r+10)→Fin (r+12)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  refine fourteenth_diagonal_reduce_after_height_nine_three_covers_three_guards hr X T K hT ht hk hu cap φ hφ0 hφ1 ?_
  intro _V Z U _hU Up _Uu _Ucap _vu _vo hZ _L _O C full ho _conn _card reg _allPairs _w ω v _w0 _wl _vl _mass _fin
    h f hl hi key σ ss B P _dep _pa _h11 _pref _hit yL easy _opp single _allG pure h7q3b0 h7q3b1 h7q2b2 h7q2b3 h8q2b1 h8q3b0
    h8q2b2 h8q2b3 h8q2b4 h8q4b0 h8q3b2 h8q3b1 h9pureFour h10pureFive h10loneGuard h9loneGuard
    h9threeLoneGuard h9threeTwoGuard h10fourTwoGuard h9threeThreeGuard
  have noSmallOne : ¬(h=7 ∧ B.q=2 ∧ B.b=1) := by
    rintro ⟨hh,hq,hb⟩
    have ht : h≤8 := by rw [hh]; decide
    obtain ⟨_,_,_,_,hh',_,_⟩ := single ht hq hb
    exact (by decide : (7:Nat)≠8) (hh.symm.trans hh')
  have sz := B.size
  have hc := B.height_count
  have min := B.min_count
  have qm := B.multi
  have cap7 (a d b q h : Nat) (s : a+d+b=7) (c : a+b+q=h) : h≤q+7 := by omega
  have cover := fourteenth_final_height_saturated h B.q B.b hl hi qm min (cap7 B.a B.d B.b B.q h sz hc)
    easy pure noSmallOne h7q2b2 h7q2b3 h7q3b0 h7q3b1 h8q2b1 h8q2b2 h8q2b3 h8q2b4
    h8q3b0 h8q3b1 h8q3b2 h8q4b0 h9pureFour h9loneGuard
    h9threeLoneGuard h9threeTwoGuard h9threeThreeGuard h10loneGuard h10fourTwoGuard h10pureFive
  have rank : B.a+B.b=7 := Nat.add_right_cancel (hc.trans (cover.trans (Nat.add_comm B.q 7)))
  have fk (q f : Nat) : q+f=f+(q+7)-7 := by omega
  have target : B.q+f=r-2 := (fk B.q f).trans (cover ▸ key)
  let y := fun i j=>v (B.F i) j/ω (B.F i)
  have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
  obtain ⟨a,⟨W⟩⟩ := B.saturated_profiles_complete P rank hk sp y yL
  have wb : 0<(B.q+a)+f := Nat.lt_of_lt_of_le (by decide : 0<2)
    (Nat.le_trans qm (Nat.le_add_right B.q a |> fun h=>Nat.le_trans h (Nat.le_add_right (B.q+a) f)))
  have e := dependent_family_subtarget_energy W.arity wb
    C full reg ho (fun t=>Z (σ (W.σ t)))
    (fun i j=>limit_along_strict_steps _ _ (limit_along_strict_steps _ _ (hZ i j) σ ss) W.σ W.ss)
    (fun t=>U (σ (W.σ t))) W.A B.F W.ag B.fm W.af W.aa B.fi W.α W.ap W.am φ hφ0 hφ1 W.edges
  exact ⟨W.σ,by simpa only [target] using e⟩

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
