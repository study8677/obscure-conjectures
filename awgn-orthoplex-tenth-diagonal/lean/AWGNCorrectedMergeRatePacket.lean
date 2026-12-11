import AWGNDualThreeBlockFiniteReciprocals
import AWGNDualRatioCrossRoom
import AWGNDualPhysicalBounds

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_pos mul_le_mul_of_nonneg_left le_of_lt div_mul_cancel)

set_option maxHeartbeats 2400000 in
theorem corrected_merge_rate_packet {a b : Nat}
    (s w u lam mu D PA PB LA LB : Nat→R) (α : Nat→Fin a→R) (β : Nat→Fin b→R)
    (c g ia ib : R) (cp : 0<c) (gp : 0<g)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t)
    (one : ∀ t,lam t+mu t=1) (pa : ∀ t,0<PA t) (pb : ∀ t,0<PB t)
    (αp : ∀ t i,0<α t i) (βp : ∀ t j,0<β t j)
    (sL : RealConverges s 0) (wL : RealConverges w 0) (uL : RealConverges u 0)
    (spl : RealConverges (fun t=>s t*PA t) 0) (sbl : RealConverges (fun t=>s t*PB t) 0)
    (al : RealConverges (fun t=>s t*s t*LA t*PA t) 0)
    (bl : RealConverges (fun t=>s t*s t*LB t*PB t) 0)
    (invA : RealConverges (fun t=>1/(w t*PA t)) ia)
    (invB : RealConverges (fun t=>1/(u t*PB t)) ib)
    (sw : RealConverges (fun t=>s t/w t) 0) (su : RealConverges (fun t=>s t/u t) 0)
    (atL : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (btL : ∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0)
    (rl : RealConverges (fun t=>w t*(mu t/lam t)/u t) c)
    (dl : RealConverges (fun t=>w t*u t*D t) g) :
    (∃ J,∀ t,J≤t→0<D t) ∧
    (∀ i,RealConverges (fun t=>(mu t/lam t)*(s t*s t*D t/(α t i*α t i))) 0) ∧
    (∀ j,RealConverges (fun t=>(lam t/mu t)*(s t*s t*D t/(β t j*β t j))) 0) ∧
    RealConverges (fun t=>s t*s t*s t*s t*D t*(mu t*LA t+lam t*LB t)) 0 := by
  let r := fun t=>mu t/lam t
  have wn t : w t≠0 := by have H:=wp t;grind only
  have un t : u t≠0 := by have H:=up t;grind only
  have rn t : r t≠0 := by
    have q := (dual_positive_quantities_nonzero _ _ (mp t) (lp t)).2.2.2
    change 0<r t at q
    grind only
  have pos : ∃ J,∀ t,J≤t→0<D t := by
    obtain ⟨J,Y⟩ := limit_strict_positive_eventually dl gp
    refine ⟨J,fun t ht=>?_⟩
    have H := Y t ht
    have P := le_of_lt (mul_pos (wp t) (up t))
    by_cases e : 0<D t
    · exact e
    · have J := mul_le_mul_of_nonneg_left (show D t≤0 by grind only) P
      grind only
  have crossA i := (corrected_dual_ratio_cross_room s w u r (fun t=>α t i) (fun _=>1) D c g cp
    wn un rn (fun t=>by have H:=αp t i;grind only) (fun _=>by grind only) rl dl (atL i)
    (by simpa only [Lean.Grind.Semiring.mul_one] using su)).1
  have crossB i := (corrected_dual_ratio_cross_room s w u r (fun _=>1) (fun t=>β t i) D c g cp
    wn un rn (fun _=>by grind only) (fun t=>by have H:=βp t i;grind only) rl dl
    (by simpa only [Lean.Grind.Semiring.mul_one] using sw) (btL i)).2
  refine ⟨pos,crossA,fun i=>?_,(dual_three_block_free_scale_limits_with_finite_reciprocals
    s w u lam mu D PA PB LA LB c g ia ib cp wp up lp mp one pa pb sL wL uL spl sbl al bl invA invB sw su rl dl).2.2⟩
  have B := crossB i
  have E : (fun t=>(s t*s t*D t/(β t i*β t i))/r t)=
      (fun t=>(lam t/mu t)*(s t*s t*D t/(β t i*β t i))) := by
    funext t
    have A:=div_mul_cancel (a:=lam t) (show mu t≠0 by have J:=mp t;grind only)
    have B:=div_mul_cancel (a:=mu t) (show lam t≠0 by have J:=lp t;grind only)
    have C:=div_mul_cancel (a:=s t*s t*D t/(β t i*β t i)) (rn t)
    dsimp [r] at *
    have Q := congrArg (fun x:R=>x*(lam t/mu t)) C
    grind only
  rwa [←E]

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
