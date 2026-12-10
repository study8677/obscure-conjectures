import AWGNPhysicalDualReceiverLimitFast
import AWGNOwnedFrameReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

theorem independent_triB_rows {r s k d : Nat} (W : Fin ((r+s)+k)→Fin d→R)
    (h : CoordinateIndependent W) : CoordinateIndependent (fun i : Fin s=>W (triB i)) := by
  intro b bz i
  let c : Fin ((r+s)+k)→R := Fin.addCases (Fin.addCases (fun _ : Fin r=>0) b) (fun _ : Fin k=>0)
  have atA (i : Fin r) : c (triA i)=0 := by simp [c,triA]
  have atB (i : Fin s) : c (triB i)=b i := by simp [c,triB]
  have atF (i : Fin k) : c (triF i)=0 := by simp [c,triF]
  have C (j : Fin d) : finSum (fun i=>c i*W i j)=0 := by
    rw [finSum_three_blocks]
    simp only [atA,atB,atF,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero,
      AwgnFieldToolkit.zero_add]
    exact bz j
  exact (atB i).symm.trans (h c C (triB i))

set_option maxHeartbeats 2900000 in
theorem physical_dual_balanced_receiver_limit_unordered {m n a b d : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m) (C : CentroidBlock m)
    (good : CentroidBlock m→Prop) (og : ∀ i,good (o i)) (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (cg : good C)
    (ab : ∀ i j,A i≠B j) (ac : ∀ i,A i≠C) (bc : ∀ j,B j≠C)
    (α θ : Nat→Fin a→R) (β γ : Nat→Fin b→R)
    (s w u lam mu LA LB : Nat→R)
    (K S H Q G F M q g0 : R)
    (S0 : 0≤S) (Hp : 0<H) (Q0 : 0≤Q) (G0 : 0≤G) (Fp : 0<F) (M0 : 0≤M) (qp : 0<q) (gp : 0<g0)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t) (one : ∀ t,lam t+mu t=1)
    (lap : ∀ t,0<LA t) (lbp : ∀ t,0<LB t)
    (αp : ∀ t i,0<α t i) (βp : ∀ t i,0<β t i)
    (αm : ∀ t,finSum (α t)=1) (βm : ∀ t,finSum (β t)=1)
    (θ0 : ∀ t i,0≤θ t i) (γ0 : ∀ t i,0≤γ t i)
    (sum : ∀ t,finSum (θ t)+finSum (γ t)=1)
    (domA : ∀ t i,lam t*α t i≤2*θ t i ∧ θ t i≤2*lam t*α t i)
    (domB : ∀ t i,mu t*β t i≤2*γ t i ∧ γ t i≤2*mu t*β t i)
    (sL : RealConverges s 0) (wL : RealConverges w 0) (uL : RealConverges u 0)
    (atL : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (btL : ∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0)
    (rl : RealConverges (fun t=>w t*(mu t/lam t)/u t) q) :
    let N := fun t D=>centroidRawProfile (Z t D)
    let X := fun t i=>Z t (A i)
    let Y := fun t j=>Z t (B j)
    let U := fun t=>Z t C
    let D := fun t=>K-dot (coordinates (X t) (α t)) (coordinates (Y t) (β t))
    let PA := fun t=>finSum (fun i=>α t i*N t (A i))
    let PB := fun t=>finSum (fun i=>β t i*N t (B i))
    RealConverges (fun t=>w t*u t*D t) g0 →
    (∀ j,good j→RealConverges (fun t=>s t*N t j) 0) →
    RealConverges (fun t=>s t*s t*LA t*PA t) 0 →
    RealConverges (fun t=>s t*s t*LB t*PB t) 0 →
    RealConverges (fun t=>1/(w t*PA t)) 0 →
    RealConverges (fun t=>1/(u t*PB t)) 0 →
    (∀ t i,N t (A i)≤LA t*α t i) → (∀ t i,N t (B i)≤LB t*β t i) →
    (∀ t i,(∀ j,o i≠A j)→(∀ j,o i≠B j)→N t (o i)≤F) → (∀ t,N t C≤F) →
    (∀ t i,realAbs (dot (U t) (W t i))≤M) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t j,good j→∀ i,realAbs (dot (Z t j) (W t i))≤(Q*s t)*N t j*N t (o i)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (o i)) (Z t (o j)))) →
    (∀ t i j,good j→o i≠j→realAbs (dot (W t i) (Z t j))≤(S*s t)*(K-dot (Z t (o i)) (Z t j))) →
    (∀ t i j,good i→good j→i≠j→dot (Z t i) (Z t j)≤K) →
    (∀ t,orthogonalResidual (W t) (hW t)
      (fun j=>coordinates (X t) (θ t) j+coordinates (Y t) (γ t) j)=(fun _=>0)) →
    RealConverges (fun t=>dot (coordinates (X t) (θ t)) (U t)+dot (coordinates (Y t) (γ t)) (U t)) 0 := by
  classical
  intro N X Y U D PA PB dl shr al bl invA invB NA NB NF CF MU gc xc sm gs xs cap zero
  let SA := fun i=>decide (∃ j,o i=A j)
  let SB := fun i=>decide (∃ j,o i=B j)
  obtain ⟨ra,rb,rf,p,pinv,size,hp,hq,ah,bh,fh⟩ := finite_row_owners_three_groups SA SB
  have ha i : ∃ j,o (p (triA i))=A j := of_decide_eq_true (ah i)
  have hb i : ∃ j,o (p (triB i))=B j := of_decide_eq_true (bh i).2
  let oa := fun i=>Classical.choose (ha i)
  let ob := fun i=>Classical.choose (hb i)
  let V := fun t i=>W t (p i)
  let ow := fun i=>o (p i)
  have rin t := orthogonal_residual_reindex_size size (W t) p pinv hp hq (hW t)
  let Hv := fun t=>Classical.choose (rin t)
  have HA t := independent_triA_rows (V t) (Hv t)
  have HB t := independent_triB_rows (V t) (Hv t)
  have OA i : ow (triA i)=A (oa i) := Classical.choose_spec (ha i)
  have OB i : ow (triB i)=B (ob i) := Classical.choose_spec (hb i)
  have HZ t :
      orthogonalResidual (V t) (Hv t) (fun j=>coordinates (X t) (θ t) j+coordinates (Y t) (γ t) j)=(fun _=>0) :=
    (Classical.choose_spec (rin t) _).trans (zero t)
  have AF i j : ow (triF i)≠A j := by
    intro H
    have x : SA (p (triF i))=true := decide_eq_true (show ∃ j,o (p (triF i))=A j from ⟨j,H⟩)
    rw [(fh i).1] at x
    contradiction
  have BF i j : ow (triF i)≠B j := by
    intro H
    have x : SB (p (triF i))=true := decide_eq_true (show ∃ j,o (p (triF i))=B j from ⟨j,H⟩)
    rw [(fh i).2] at x
    contradiction
  have axis t i j : axisDefect (V t) i j=axisDefect (W t) (p i) (p j) := by
    by_cases h : i=j
    · subst j; simp [axisDefect,V]
    · have h' : p i≠p j := by intro E;exact h ((hp i).symm.trans ((congrArg pinv E).trans (hp j)))
      simp [axisDefect,V,h,h']
  have sum' t : finSum (fun i=>N t (ow i)*N t (ow i))=finSum (fun i=>N t (o i)*N t (o i)) := by
    dsimp [ow]
    subst n
    exact fin_sum_reindex p pinv hp hq (fun i=>N t (o i)*N t (o i))
  exact physical_dual_balanced_receiver_limit_fast V Hv Z ow A B C oa ob HA HB OA OB good (fun i=>og (p i))
    ag bg cg ab ac bc α θ β γ s w u lam mu LA LB K S H Q G F M q g0
    S0 Hp Q0 G0 Fp M0 qp gp sp wp up lp mp one lap lbp αp βp αm βm θ0 γ0 sum domA domB
    sL wL uL atL btL rl dl shr al bl invA invB NA NB
    (fun t i=>NF t (p (triF i)) (AF i) (BF i)) CF (fun t i=>MU t (p i))
    (fun t i j=>by rw [axis];exact gc t (p i) (p j))
    (fun t j jg i=>xc t j jg (p i)) (fun t=>by rw [sum'];exact sm t)
    (fun t i j ne=>by rw [axis];exact gs t (p i) (p j) ne)
    (fun t i j jg ne=>xs t (p i) j jg ne) cap HZ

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
