import AWGNPhysicalASSharpTransfer
import AWGNPhysicalMovingReferencePacket
import AWGNShiftPhysicalReceiverProduct

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 4400000 in
theorem physical_merged_groups_with_bounded_companion {m n d a b ra rb k rc : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R)
    (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ j,good (B j)) (AB : ∀ i j,A i≠B j)
    (p : Fin (ra+rb)→Fin n) (pi : ∀ i j,p i=p j→i=j)
    (oa : Fin ra→Fin a) (ob : Fin rb→Fin b)
    (pa : ∀ i,o (p (Fin.castAdd rb i))=A (oa i)) (pb : ∀ j,o (p (Fin.natAdd ra j))=B (ob j))
    (hi : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (ha : ∀ t,CoordinateIndependent (fun i : Fin ra=>W t (p (Fin.castAdd rb i))))
    (hb : ∀ t,CoordinateIndependent (fun j : Fin rb=>W t (p (Fin.natAdd ra j))))
    (W0 : Fin n→Fin d→R) (W0i : CoordinateIndependent W0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (E : Nat→Fin d→R) (x : Fin d→R) (amp : Nat→R)
    (EN : ∀ t i,dot (E t) (W t i)=0) (EL : ∀ j,RealConverges (fun t=>E t j) (x j))
    (Csite : Fin 2→CentroidBlock m) (cg : ∀ j,good (Csite j))
    (CA : ∀ i j,Csite i≠A j) (CB : ∀ i j,Csite i≠B j) (v : Fin 2→Fin d→R)
    (vp : 0<dot x (v 0)) (vn : dot x (v 1)<0)
    (pC : Fin rc→Fin n) (piC : ∀ i j,pC i=pC j→i=j)
    (oc : Fin rc→Fin 2) (co : ∀ j,o (pC j)=Csite (oc j))
    (hc : ∀ t,CoordinateIndependent (fun j=>W t (pC j)))
    (h0C : CoordinateIndependent (fun j=>W0 (pC j)))
    (δ inv : Nat→Fin 2→R) (LC : Nat→R)
    (δp : ∀ t j,0<δ t j) (δ1 : ∀ t,finSum (δ t)=1)
    (ip : ∀ t j,0<inv t j) (iL : ∀ j,RealConverges (fun t=>inv t j) 0)
    (density : ∀ j,RealConverges (fun t=>inv t j/δ t j) 0) (LC0 : ∀ t,0≤LC t)
    (F : Fin k→CentroidBlock m) (fg : ∀ i,good (F i))
    (FA : ∀ i j,F i≠A j) (FB : ∀ i j,F i≠B j) (FC : ∀ i j,F i≠Csite j)
    (f : Fin k→Fin d→R) (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (Fmax : Fin k→R) (Fmax0 : ∀ i,0≤Fmax i)
    (live : Fin n→Prop) (isC : Fin n→Bool) (ol : Fin n→Fin 2)
    (mask : ∀ i,isC i=true→o i=Csite (ol i)) (coversC : ∀ i,isC i=true→∃ j,pC j=i)
    (part : ∀ i,isC i=false→live i ∨ ∃ j,p j=i)
    (liveA : ∀ i,live i→∀ j,o i≠A j) (liveB : ∀ i,live i→∀ j,o i≠B j) (liveC : ∀ i,live i→∀ j,o i≠Csite j)
    (mag : Fin n→R) (mag0 : ∀ i,live i→0≤mag i)
    (lim : Fin n→Fin d→R) (limZ : ∀ i,live i→∀ j,RealConverges (fun t=>Z t (o i) j) (lim i j))
    (α θ : Nat→Fin a→R) (β γ : Nat→Fin b→R) (lam mu LA LB : Nat→R)
    (sp : ∀ t,0<s t) (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t)
    (αp : ∀ t i,0<α t i) (βp : ∀ t j,0<β t j)
    (α1 : ∀ t,finSum (α t)=1) (β1 : ∀ t,finSum (β t)=1)
    (θ0 : ∀ t i,0≤θ t i) (γ0 : ∀ t j,0≤γ t j)
    (LA0 : ∀ t,0≤LA t) (LB0 : ∀ t,0≤LB t)
    (one : ∀ t,lam t+mu t=1) (sL : RealConverges s 0)
    (sum : ∀ t,finSum (θ t)+finSum (γ t)=1)
    (lowA : ∀ t i,lam t*α t i≤2*θ t i) (lowB : ∀ t j,mu t*β t j≤2*γ t j)
    (domA : ∀ t i,θ t i≤2*lam t*α t i) (domB : ∀ t j,γ t j≤2*mu t*β t j) :
    let N := fun t D=>centroidRawProfile (Z t D)
    let X := fun t i=>Z t (A i)
    let Y := fun t j=>Z t (B j)
    let PA := fun t=>finSum (fun i=>α t i*N t (A i))
    let PB := fun t=>finSum (fun j=>β t j*N t (B j))
    let U := fun t=>coordinates (X t) (θ t)
    let V := fun t=>coordinates (Y t) (γ t)
    let Wp := fun t i=>W t (p i)
    let P := fun t=>orthogonalResidual (fun i : Fin ra=>Wp t (Fin.castAdd rb i)) (ha t) (U t)
    let Rb := fun t=>orthogonalResidual (fun j : Fin rb=>Wp t (Fin.natAdd ra j)) (hb t) (V t)
    let Pre := fun t j=>P t j+Rb t j
    let D := fun t=>K-dot (coordinates (X t) (α t)) (coordinates (Y t) (β t))
    (∀ t i,N t (A i)≤LA t*α t i) →
    (∀ t j,N t (B j)≤LB t*β t j) →
    RealConverges (fun t=>s t*s t*LA t*PA t) 0 →
    RealConverges (fun t=>s t*s t*LB t*PB t) 0 →
    (∃ J,∀ t,J≤t→0<D t) →
    (∀ i,RealConverges (fun t=>(mu t/lam t)*(s t*s t*D t/(α t i*α t i))) 0) →
    (∀ j,RealConverges (fun t=>(lam t/mu t)*(s t*s t*D t/(β t j*β t j))) 0) →
    let Xall : Nat→Fin (a+b)→Fin d→R := fun t=>Fin.addCases (X t) (Y t)
    let weights : Nat→Fin (a+b)→R := fun t=>Fin.addCases (θ t) (γ t)
    let RAW := fun t=>coordinates (Xall t) (weights t)
    let _P_AS := fun t=>orthogonalResidual (Wp t) (hi t) (Pre t)
    let VC := fun t=>coordinates (fun j=>Z t (Csite j)) (δ t)
    let PC := fun t=>orthogonalResidual (fun j=>W t (pC j)) (hc t) (VC t)
    RealConverges (fun t=>s t*s t*s t*s t*D t*(mu t*LA t+lam t*LB t)) 0 →
    (∀ t j,orthogonalResidual (W t) (frame.2.2.2.2.2.2.2.1 t) (RAW t) j=amp t*E t j) →
    (∀ t,inv t 0*N t (Csite 0)≤1) →
    (∀ j l,RealConverges (fun t=>inv t j*Z t (Csite j) l) (v j l)) →
    (∀ l,RealConverges (fun t=>PC t l) 0) →
    (∀ t j,N t (Csite j)≤LC t*δ t j) →
    RealConverges (fun t=>s t*s t*LC t*finSum (fun j=>δ t j*N t (Csite j))) 0 →
    (∀ t j,N t (F j)≤Fmax j) →
    (∀ t i,live i→N t (o i)≤mag i) →
    ∃ J : Nat,∃ γC : Nat→Fin 2→R,
      (∀ t j,0<γC t j) ∧ (∀ t,finSum (γC t)=1) ∧
      let V := fun t=>coordinates (fun j=>Z (t+J) (Csite j)) (γC t)
      RealConverges (fun t=>dot (RAW (t+J)) (V t)) 0 ∧
      (∀ j,RealConverges (fun t=>dot (RAW (t+J)) (Z (t+J) (F j))) 0) ∧
      ∀ j,RealConverges (fun t=>dot (V t) (Z (t+J) (F j))) 0 := by
  intro N X Y PA PB U V Wp P Rb Pre D NA NB la lb pos restA restB Xall weights RAW P_AS VC PC
    free rawRay invCap vl QL CN Crate FN magN
  obtain ⟨J,aerr,eaxis,a0,aL,e0,eL,full,zeros,out,axout⟩ := physical_AS_sharp_transfer W Z o good s K H Q S G frame
    A B ag bg AB p pi oa ob pa pb hi ha hb α θ β γ lam mu LA LB sp lp mp αp βp α1 β1
    θ0 γ0 LA0 LB0 sum lowA lowB domA domB NA NB la lb pos restA restB
  have FinProd := physical_AS_finite_outer_products W Z o good s K H Q S G frame A B ag bg AB p pi oa ob pa pb hi ha hb
    α θ β γ lam mu LA LB sp lp mp αp βp α1 β1 θ0 γ0 LA0 LB0 one sL domA domB NA NB la lb pos restA restB free
  let τ := fun t=>t+J
  have T : StrictSteps τ := fun t=>by dsimp [τ];omega
  have sh (x : Nat→R) (r : R) (h : RealConverges x r) : RealConverges (fun t=>x (τ t)) r :=
    convergence_after_common_tail _ _ h J
  let W' := fun t=>W (τ t)
  let Z' := fun t=>Z (τ t)
  let s' := fun t=>s (τ t)
  let M' := fun t=>RAW (τ t)
  let P' := fun t=>P_AS (τ t)
  let E' := fun t=>E (τ t)
  have fr := physical_frame_sync_strict Z W o good s K H Q S G frame τ T
  have ray t j : orthogonalResidual (W' t) (fr.2.2.2.2.2.2.2.1 t) (P' t) j=amp (τ t)*E' t j := by
    change orthogonalResidual (W (τ t)) (frame.2.2.2.2.2.2.2.1 (τ t)) (P_AS (τ t)) j=_
    rw [full t]
    exact rawRay _ _
  have part' i (h : isC i=false) : live i ∨ ∀ t,dot (P' t) (W' t i)=0 := by
    rcases part i h with h'|⟨j,jp⟩
    · exact Or.inl h'
    · refine Or.inr (fun t=>?_ )
      change dot (P_AS (τ t)) (W (τ t) i)=0
      rw [←jp,dot_comm]
      exact zeros t j
  have fin (Kj : Nat) i (l : live i) (c b : Nat→R) (bLim : R)
      (b0 : ∀ t,0≤b t) (bl : RealConverges b bLim) (v : ∀ t,realAbs (c t)≤s' (t+Kj)*b t) :
      RealConverges (fun t=>dot (P' (t+Kj)) (W' (t+Kj) i)*c t) 0 := by
    have H :=
      physical_receiver_product_tail_lift (fun t=>dot (P_AS t) (W t i)) s
        (FinProd i (liveA i l) (liveB i l) (mag i) (mag0 i l) (fun t=>magN t i l)) (Kj+J) c b bLim b0 bl
    have V : ∀ t,realAbs (c t)≤s (t+(Kj+J))*b t := by
      intro t
      have Rr := v t
      change _≤s (t+Kj+J)*b t at Rr
      simpa only [Nat.add_assoc] using Rr
    have Hh := H V
    simpa only [P',W',τ,Nat.add_assoc] using Hh
  obtain ⟨J2,θC,cpos,csum,MC,MF,CF⟩ := retuned_physical_companion_closure W' W0 Z' o good s' K H Q S G fr
    W0i (fun i j=>sh _ _ (WL i j)) (fun t=>sp (τ t)) M' P' E' (fun t=>amp (τ t)) x (fun t i=>EN (τ t) i)
    (fun j=>sh _ _ (EL j)) ray Csite cg v vp vn pC piC oc co (fun t=>hc (τ t)) h0C
    (fun t=>δ (τ t)) (fun t=>inv (τ t)) (fun t=>LC (τ t))
    (fun t j=>δp _ j) (fun t=>δ1 _) (fun t j=>ip _ j) (fun j=>sh _ _ (iL j)) (fun j=>sh _ _ (density j)) (fun _=>LC0 _)
    F fg FC f (fun i j=>sh _ _ (fL i j)) Fmax Fmax0 live isC ol mask coversC part' liveC
    mag mag0 lim (fun i l j=>sh _ _ (limZ i l j)) aerr eaxis S a0 aL e0 eL
    (fun t=>invCap (τ t)) (fun j l=>sh _ _ (vl j l)) (fun l=>sh _ _ (QL l)) (fun t j=>CN (τ t) j)
    (sh _ _ Crate) (fun t j=>FN (τ t) j) (fun t i l=>magN (τ t) i l)
    (fun t j=>out t (Csite j) ⟨cg j, CA j, CB j⟩)
    (fun t j=>out t (F j) ⟨fg j, FA j, FB j⟩)
    (fun t i j eq=>by
      change realAbs (dot (W (τ t) i) (P_AS (τ t)))≤s (τ t)*eaxis t*(K-dot (RAW (τ t)) (Z (τ t) (Csite j)))
      rw [←eq]
      exact axout t i (by rw [eq];exact ⟨cg j,CA j,CB j⟩)) fin
  refine ⟨J2+J,θC,cpos,csum,?_,?_,?_⟩
  · simpa only [M',Z',τ,Nat.add_assoc] using MC
  · simpa only [M',Z',τ,Nat.add_assoc] using MF
  · simpa only [M',Z',τ,Nat.add_assoc] using CF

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
