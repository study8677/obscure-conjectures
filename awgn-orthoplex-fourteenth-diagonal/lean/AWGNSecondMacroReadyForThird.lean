import AWGNPairExteriorDeficitRates
import AWGNSecondBalanceScaleDrop
import AWGNGeneralMacroDeficitLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum)
open AwgnFieldToolkit (mul_nonneg mul_pos le_of_lt mul_le_mul_of_nonneg_left)

set_option maxHeartbeats 1450000 in
/-- Export the second macro's complete ordered source budgets and its
vanishing previous-scale profile for a third physical balance. -/
theorem second_macro_ready_for_third {d : Nat}
    (A : Nat→Fin 2→Fin d→R) (B : Nat→Fin d→R)
    (A' : Nat→Fin 2→Fin d→R) (B' Pold Re : Nat→Fin d→R)
    (α θ u : Nat→Fin 2→R) (γ : Nat→Fin 3→R)
    (w b r s LA a : Nat→R) (K c cA : R) (e q : Fin d→R)
    (wp : ∀ t,0<w t) (bp : ∀ t,0<b t) (rp : ∀ t,0<r t) (up : ∀ t i,0<u t i)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (_gp : ∀ t i,0<γ t i) (gm : ∀ t,finSum (γ t)=1)
    (θp : ∀ t i,0<θ t i) (θb : ∀ t i,α t i/2≤θ t i ∧ θ t i≤2*α t i)
    (γA : ∀ t i,γ t (Fin.castAdd 1 i)*(1+r t)=θ t i)
    (γB : ∀ t,γ t 2*(1+r t)=r t)
    (rL : RealConverges (fun t=>w t*r t/b t) c)
    (c0 : 0<c) (ca : 0<cA) (ep : 0<dot e e) (eq : dot e q=0)
    (s0 : ∀ t,0≤s t) (la0 : ∀ t,0≤LA t) (a0 : ∀ t,0≤a t) (aL : RealConverges a 0)
    (bal : ∀ t i,centroidRawProfile (A t i)≤LA t*α t i)
    (old : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (A t i))) 0)
    (K0 : 0≤K)
    (cap : ∀ t i j,i≠j→dot (pairExteriorSources (A t) (fun _ : Fin 1=>B t) i)
      (pairExteriorSources (A t) (fun _ : Fin 1=>B t) j)≤K)
    (sA : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (sB : RealConverges (fun t=>s t/b t) 0)
    (eL : ∀ j,RealConverges (fun t=>Re t j) (e j))
    (aL0 : ∀ j,RealConverges (fun t=>u t 0*A' t 0 j) (e j))
    (aL1 : ∀ j,RealConverges (fun t=>u t 1*A' t 1 j) (-(cA*e j)))
    (bL : ∀ j,RealConverges (fun t=>b t*B t j) (q j))
    (bL' : ∀ j,RealConverges (fun t=>b t*B' t j) (q j))
    (w0 : RealConverges w 0) (b0 : RealConverges b 0)
    (first : ∀ j,RealConverges (fun t=>w t*Pold t j) (-(c*q j)))
    (first' : ∀ j,RealConverges (fun t=>w t*(α t 0*A' t 0 j+α t 1*A' t 1 j)) (-(c*q j)))
    (ex : ∀ t,dot (Re t) (coordinates (pairExteriorSources (A' t) (fun _ : Fin 1=>B' t)) (γ t))=0)
    (err : ∀ t,realAbs (dot (coordinates (A t) (α t)) (B t)-dot (Pold t) (B t))≤
      a t*(K-dot (coordinates (A t) (α t)) (B t))) :
    (∀ j,RealConverges (fun t=>w t*(1+r t)*coordinates
      (pairExteriorSources (A' t) (fun _ : Fin 1=>B' t)) (γ t) j) 0) ∧
    (∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit
      (pairExteriorSources (A t) (fun _ : Fin 1=>B t)) K i j*γ t j/γ t i) 0) := by
  let P := fun t=>coordinates (pairExteriorSources (A' t) (fun _ : Fin 1=>B' t)) (γ t)
  have γsum t : γ t 0+γ t 1+γ t 2=1 := by
    have H := gm t
    unfold finSum at H
    change γ t 0+(γ t 1+(γ t 2+0))=1 at H
    grind only
  have ηA0 t : γ t 0*(1+r t)=θ t 0 := γA t 0
  have ηA1 t : γ t 1*(1+r t)=θ t 1 := γA t 1
  have θmass t : θ t 0+θ t 1=α t 0+α t 1 := by
    have U := am t
    unfold finSum at U
    change α t 0+(α t 1+0)=1 at U
    have D := γsum t
    have P := ηA0 t
    have Q := ηA1 t
    have Rb := γB t
    have F := congrArg (fun x:R=>x*(1+r t)) D
    grind only
  have scale t j : (1+r t)*P t j=θ t 0*A' t 0 j+θ t 1*A' t 1 j+r t*B' t j := by
    unfold P coordinates finSum
    have P := ηA0 t
    have Q := ηA1 t
    have D := γB t
    change (1+r t)*(γ t 0*A' t 0 j+
      (γ t 1*A' t 1 j+(γ t 2*B' t j+0)))=_
    grind only
  have rE t : dot (Re t) (fun j=>θ t 0*A' t 0 j+θ t 1*A' t 1 j+r t*B' t j)=0 := by
    rw [←funext (scale t),dot_scale_right_real,ex,AwgnFieldToolkit.mul_zero]
  constructor
  · intro j
    have H := exact_second_balance_drops_old_scale A' B' Re α θ u r w b e q c cA
      rp wp bp up c0 ca ep eq eL aL0 aL1 bL' first' rL θmass rE j
    have E : (fun t=>w t*(1+r t)*P t j)=(fun t=>w t*(θ t 0*A' t 0 j+θ t 1*A' t 1 j+r t*B' t j)) := by
      funext t
      have S := scale t j
      grind only
    change RealConverges (fun t=>w t*(1+r t)*P t j) 0
    rwa [E]
  · have cross t (i : Fin 2) : dot (A t i) (B t)≤K := by
      have NE : Fin.castAdd 1 i≠Fin.natAdd 2 (0:Fin 1) := by
        intro H
        have E:=congrArg (fun x:Fin 3=>x.val) H
        change i.val=2 at E
        omega
      simpa only [pairExteriorSources_left,pairExteriorSources_right] using cap t _ _ NE
    have Cmax t : dot (coordinates (A t) (α t)) (B t)≤K :=
      centroid_dot_cap _ _ _ K (am t) (fun i=>le_of_lt (ap t i)) (cross t)
    have Norm := macro_deficit_product_limit_general (fun t=>coordinates (A t) (α t)) Pold B w b a K
      (fun j=> -(c*q j)) q w0 b0 (fun t=>le_of_lt (wp t)) (fun t=>le_of_lt (bp t)) aL a0
      first bL Cmax err
    have targetBound i : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→w t*α t i*b t*(K-dot (A t i) (B t))≤C := by
      obtain ⟨N,H⟩ := Norm 1 (by grind only)
      let C := realAbs (-(dot (fun j=> -(c*q j)) q))+1
      have C0 : 0≤C := by have H:=(realAbs_bounds (-(dot (fun j=> -(c*q j)) q))).1;dsimp[C];grind only
      refine ⟨C,C0,N,fun t nt=>?_⟩
      let D := fun i=>K-dot (A t i) (B t)
      have D0 i : 0≤D i := by have J:=cross t i;dsimp[D];grind only
      have X := finite_sum_entry_le (fun i=>α t i*D i) (fun i=>mul_nonneg (le_of_lt (ap t i)) (D0 i)) i
      have Eq : finSum (fun i=>α t i*D i)=K-dot (coordinates (A t) (α t)) (B t) := by
        rw [dot_comm,AwgnFieldProjection.dot_coordinates]
        have E : (fun i=>α t i*D i)=(fun i=>K*α t i-α t i*dot (B t) (A t i)) := by
          funext i;unfold D;rw [dot_comm];grind only
        rw [E,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale,am,Lean.Grind.Semiring.mul_one]
      rw [Eq] at X
      have P := mul_le_mul_of_nonneg_left X (mul_nonneg (le_of_lt (wp t)) (le_of_lt (bp t)))
      have S := (H t nt).1
      have G := (realAbs_bounds (-(dot (fun j=> -(c*q j)) q))).2.2
      dsimp [D] at P
      dsimp [C];grind only
    have RL := pair_exterior_ordered_gap_rates (h:=1) A (fun t _=>B t) α θ (fun t _=>r t) (fun t _=>b t)
      w s LA K K0 s0 la0 ap θp (fun t _=>rp t) (fun t _=>bp t) wp
      (fun t i=>(θb t i).1) (fun t i=>(θb t i).2) bal old cap sA (fun _=>sB)
      (fun _=>c) (fun _=>c0) (fun _=>rL) (fun i _=>targetBound i)
      (fun i j=>by
        have E : i=j := Fin.ext (by have I:=i.isLt;have J:=j.isLt;omega)
        subst j
        exact ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>by rw [zeroSelfDeficit,ite_eq_left rfl,AwgnFieldToolkit.mul_zero];exact AwgnFieldToolkit.le_refl⟩)
    have γsame t (i : Fin 3) : γ t i=normalizedWeights (pairExteriorSources (θ t) (fun _ : Fin 1=>r t)) i := by
      have ms : finSum (pairExteriorSources (θ t) (fun _ : Fin 1=>r t))=1+r t := by
        unfold finSum
        change θ t 0+(θ t 1+(r t+0))=1+r t
        have M := θmass t
        have S := am t
        unfold finSum at S
        change α t 0+(α t 1+0)=1 at S
        grind only
      have W : normalizedWeights (pairExteriorSources (θ t) (fun _ : Fin 1=>r t)) i*(1+r t)=
          pairExteriorSources (θ t) (fun _ : Fin 1=>r t) i := by
        unfold normalizedWeights
        rw [ms]
        exact AwgnFieldToolkit.div_mul_cancel (by have P:=rp t;grind only)
      have S : γ t i*(1+r t)=pairExteriorSources (θ t) (fun _ : Fin 1=>r t) i := by
        refine Fin.addCases (m:=2) (n:=1) (fun i=>?_) (fun i=>?_) i
        · simpa only [pairExteriorSources_left] using γA t i
        · have H : Fin.natAdd 2 i=(2:Fin 3) := Fin.ext (by change 2+i.val=2;have P:=i.isLt;omega)
          rw [pairExteriorSources_right,H]
          exact γB t
      apply AwgnFieldToolkit.le_antisymm <;> apply positive_scale_le_cancel (show 0<1+r t by have H:=rp t;grind only) <;> grind only
    intro i j
    have H := RL i j
    have E : (fun t=>s t*s t*zeroSelfDeficit (pairExteriorSources (A t) (fun _ : Fin 1=>B t)) K i j*γ t j/γ t i)=
      (fun t=>s t*s t*zeroSelfDeficit (pairExteriorSources (A t) (fun _ : Fin 1=>B t)) K i j*
        normalizedWeights (pairExteriorSources (θ t) (fun _ : Fin 1=>r t)) j/
        normalizedWeights (pairExteriorSources (θ t) (fun _ : Fin 1=>r t)) i) := by funext t;rw [γsame t j,γsame t i]
    rwa [E]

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
