import AWGNRegularOneReserveTerminal
import AWGNEighthNestedPacketTransport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

theorem nested_pair_coarse_along {s u v A B : Nat→R} {σ : Nat→Nat} (ss : StrictSteps σ)
    (old : NestedPairCoarseGauges s u v A B) :
    NestedPairCoarseGauges (fun t=>s (σ t)) (fun t=>u (σ t)) (fun t=>v (σ t))
      (fun t=>A (σ t)) (fun t=>B (σ t)) := by
  obtain ⟨⟨l,a,b,L,P,lp,ap,bp,L0,lo,hi,maj,bnd,sm⟩⟩ := old
  exact ⟨⟨(fun t=>l (σ t)),(fun t=>a (σ t)),(fun t=>b (σ t)),(fun t=>L (σ t)),(fun t=>P (σ t)),
    (fun t=>lp _),(fun t=>ap _),(fun t=>bp _),(fun t=>L0 _),(fun t=>lo _),(fun t=>hi _),(fun t=>maj _),
    (fun t=>bnd _),limit_along_strict_steps _ _ sm σ ss⟩⟩

theorem nested_sharp_along {s u v D : Nat→R} {σ : Nat→Nat} (ss : StrictSteps σ)
    (old : NestedDirectedSharpGauges s u v D) :
    NestedDirectedSharpGauges (fun t=>s (σ t)) (fun t=>u (σ t)) (fun t=>v (σ t)) (fun t=>D (σ t)) := by
  obtain ⟨⟨g,h,e,L,H,C,gp,hp,ep,Lp,H0,C0,lo,hi,bd,room⟩⟩ := old
  exact ⟨⟨(fun t=>g (σ t)),(fun t=>h (σ t)),(fun t=>e (σ t)),L,H,C,(fun t=>gp _),(fun t=>hp _),
    (fun t=>ep _),Lp,H0,C0,(fun t=>lo _),(fun t=>hi _),(fun t=>bd _),
    limit_along_strict_steps _ _ room σ ss⟩⟩

set_option maxHeartbeats 17000000 in
theorem regular_partial_with_one_reserve_closed {m n a h d k : Nat}
    (dim : d=n+(h+1)+1) (anchor : Fin a)
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WI : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (E : Fin h→Fin d→R) (u v : Fin d→R) (EI : CoordinateIndependent (joinVectors E (fun _ : Fin 1=>u)))
    (EW : ∀ i j,dot (W0 i) (joinVectors E (fun _ : Fin 1=>u) j)=0)
    (vW : ∀ i,dot (W0 i) v=0) (vE : ∀ i,dot (joinVectors E (fun _ : Fin 1=>u) i) v=0)
    (vI : CoordinateIndependent (fun _ : Fin 1=>v))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin a→CentroidBlock m) (B C : CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : good B) (cg : good C)
    (inj : Function.Injective (appendReservedOwner (appendReservedOwner A B) C))
    (F : Fin (k+1)→CentroidBlock m) (f : Fin (k+1)→Fin d→R) (fg : ∀ i,good (F i))
    (fa : ∀ i j,F i≠A j) (fb : ∀ i,F i≠B) (fc : ∀ i,F i≠C)
    (cover : ∀ i,(∀ j,o i≠appendReservedOwner (appendReservedOwner A B) C j)→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fW : ∀ i j,dot (W0 i) (f j)=0)
    (fH : ∀ i j,dot (joinVectors E (fun _ : Fin 1=>u) i) (f j)=0)
    (s w q g N : Nat→R) (K H Q S G : R) (K0 : 0≤K) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (gp : ∀ t,0<g t)
    (qp : ∀ t,0<q t) (Np : ∀ t,0<N t) (gEq : ∀ t,g t=w t*N t)
    (sL : RealConverges s 0) (qL : RealConverges q 0)
    (sw : RealConverges (fun t=>s t/w t) 0) (sn : RealConverges (fun t=>s t*N t) 0)
    (gap : RealConverges (fun t=>g t/q t) 0)
    (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (room : ∀ j i,∃ B:R,0≤B ∧ ∃ T,∀ t,T≤t→realAbs (D t j i/(g t*α t i))≤B)
    (x : Fin d→R) (c LB LC : R) (cp : 0<c) (anti : x=(fun j=> -(c*u j))) :
    let AA := fun t i=>Z t (A i)
    let BB := fun t=>Z t B
    let CC := fun t=>Z t C
    let hw := fr.2.2.2.2.2.2.2.1
    let z := fun t=>compactSiteWeight (fun _ : Fin 1=>BB t) 0
    let zc := fun t=>compactSiteWeight (fun _ : Fin 1=>CC t) 0
    let NA := fun t i=>centroidRawProfile (AA t i)
    (∀ i j,RealConverges (fun t=>coordinates (fun l=>orthogonalResidual (W t) (hw t) (AA t l)) (D t i) j) (E i j)) →
    (∀ j,RealConverges (fun t=>z t*BB t j) (u j)) →
    (∀ j,RealConverges (fun t=>zc t*CC t j) (v j)) →
    RealConverges z 0 → RealConverges zc 0 →
    (∀ j,RealConverges (fun t=>q t*orthogonalResidual (W t) (hw t) (coordinates (AA t) (α t)) j) (x j)) →
    RealConverges (fun t=>q t*z t*(K-dot (coordinates (AA t) (α t)) (BB t))) LB →
    RealConverges (fun t=>q t*zc t*(K-dot (coordinates (AA t) (α t)) (CC t))) LC →
    (∀ i,RealConverges (fun t=>s t/(g t*α t i)) 0) →
    (∀ i j,i≠j→(NestedPairCoarseGauges s (fun t=>α t i) (fun t=>α t j) (fun t=>NA t i) (fun t=>NA t j)) ∨
      (NestedDirectedSharpGauges s (fun t=>α t i) (fun t=>α t j) (fun t=>K-dot (AA t i) (AA t j)))) →
    (∀ i,(∃ M : Nat→R,(∀ t,0≤M t) ∧ (∀ t,NA t i≤M t*(N t*α t i)) ∧
        RealConverges (fun t=>s t*s t*M t) 0) ∨
      (∃ z' : Nat→R,∃ C : R,0<C ∧ (∀ t,0<z' t) ∧ (∀ t,z' t*NA t i=1) ∧
        RealConverges (fun t=>s t/z' t) 0 ∧ RealConverges (fun t=>g t*α t i/z' t) C)) →
    let active := appendReservedOwner A B
    let whole := appendReservedOwner active C
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ θ : Nat→Fin (a+2)→R,
      (∀ t i,0≤θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges (k+2) (fun t=>Fin.cases
        (coordinates (fun i=>Z (σ t) (whole i)) (θ t)) (fun i=>Z (σ t) (F i))) := by
  intro AA BB CC hw z zc NA oldD uL vL zL zcL xL oldB oldC oldR oldE oldF active whole
  obtain ⟨J,A',β,box,bp,bL,tp,positive,unit,_,_,entry,σ,ss,out⟩ :=
    regular_partial_with_one_virtual_reserve dim anchor W W0 WI WL E u v EI EW vW vE vI Z o good A B C ag bg cg inj
    F f fg fa fb fc cover fl fW fH s w q g N K H Q S G fr sp wp gp qp Np gEq sL qL sw sn gap
    α D ap am room x c LB LC cp anti oldD uL vL zL zcL xL oldB oldC oldR oldE oldF
  let τ := fun t=>σ t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (ss t) J
  let T := fun (f : Nat→R) (a : R) (H : RealConverges f a)=>limit_along_strict_steps f a H τ ts
  let M := fun (f : Nat→R) (a : R) (H : RealConverges f a)=>limit_along_strict_steps f a H σ ss
  let weight := fun t i=>appendReservedOwner (A' t) (β t) i/finSum (appendReservedOwner (A' t) (β t))
  have goodWhole i : good (whole i) := by
    refine Fin.addCases (motive:=fun i=>good (whole i)) ?_ ?_ i
    · intro i
      change good (appendReservedOwner active C (Fin.castAdd 1 i))
      rw [append_reserved_owner_left]
      refine Fin.addCases (motive:=fun i=>good (active i)) ?_ ?_ i
      · intro i;simpa only [active,append_reserved_owner_left] using ag i
      · intro i;simpa only [active,append_reserved_owner_right] using bg
    · intro i;simpa only [whole,append_reserved_owner_right] using cg
  have fd i j : F i≠whole j := by
    refine Fin.addCases (motive:=fun j=>F i≠whole j) ?_ ?_ j
    · intro j
      change F i≠appendReservedOwner active C (Fin.castAdd 1 j)
      rw [append_reserved_owner_left]
      refine Fin.addCases (motive:=fun j=>F i≠active j) ?_ ?_ j
      · intro j;simpa only [active,append_reserved_owner_left] using fa i j
      · intro j;simpa only [active,append_reserved_owner_right] using fb i
    · intro j;simpa only [whole,append_reserved_owner_right] using fc i
  rcases out with ed|⟨κ,y,Cc,Cp,κp,κL,yAnti,fV,yL,rat,yB⟩
  · let θ := fun t=>appendReservedOwner (weight (σ t)) (0:R)
    have pθ t i : 0≤θ t i := by
      refine Fin.addCases (motive:=fun i=>0≤θ t i) ?_ ?_ i
      · intro i;simpa only [θ,append_reserved_owner_left] using le_of_lt (positive (σ t) i)
      · intro i;change 0≤appendReservedOwner (weight (σ t)) (0:R) (Fin.natAdd (a+1) i)
        rw [append_reserved_owner_right];exact AwgnFieldToolkit.le_refl
    have mθ t : finSum (θ t)=1 := by
      dsimp only [θ]
      rw [appended_reserved_owner_mass,AwgnFieldToolkit.add_zero]
      exact unit (σ t)
    have AE t : (fun i=>Z (τ t) (whole i)) =
        joinVectors (fun i=>Z (τ t) (active i)) (fun _ : Fin 1=>Z (τ t) C) := by
      funext i
      refine Fin.addCases (motive:=fun i=>Z (τ t) (whole i)=joinVectors (fun i=>Z (τ t) (active i)) (fun _ : Fin 1=>Z (τ t) C) i) ?_ ?_ i
      · intro i;simp only [whole,append_reserved_owner_left,joinVectors,Fin.addCases_left]
      · intro i;simp only [whole,append_reserved_owner_right,joinVectors,Fin.addCases_right]
    have UE t : coordinates (fun i=>Z (τ t) (whole i)) (θ t)=
        coordinates (fun i=>Z (τ t) (active i)) (weight (σ t)) := by
      rw [AE]
      change coordinates _ (Fin.addCases (weight (σ t)) (fun _ : Fin 1=>(0:R)))=_
      rw [joined_atom_coordinates]
      funext j
      simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    exact ⟨τ,ts,θ,pθ,mθ,by simpa only [UE] using ed⟩
  · let frameτ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
    obtain ⟨J1,J2,weights,Pw,Mw,edges⟩ := regular_one_reserve_terminal dim anchor (fun t=>W (τ t)) W0 WI
      (fun i j=>T _ _ (WL i j)) E u v EI EW vW vE vI (fun t=>Z (τ t)) o good A B C goodWhole inj
      F f fg fd cover (fun i j=>T _ _ (fl i j)) fW fV fH (fun t=>s (τ t)) (fun t=>w (τ t)) (fun t=>q (τ t))
      κ (fun t=>g (τ t)) (fun t=>N (τ t)) K H Q S G K0 frameτ
      (fun t=>sp _) (fun t=>wp _) (fun t=>gp _) (fun t=>qp _) κp (fun t=>Np _) (fun t=>gEq _)
      (T _ _ sL) κL (T _ _ sw) (T _ _ sn) (T _ _ gap) (fun t=>α (τ t)) (fun t=>A' (σ t)) (fun t=>β (σ t))
      (fun t=>D (τ t)) (fun t=>ap _) (fun t i=>(box (σ t) i).1) (fun t=>am _) (fun t=>bp _)
      (fun t i=>(box (σ t) i).2.1) (fun t i=>(box (σ t) i).2.2)
      (fun j i=>by
        obtain ⟨C,C0,K,bd⟩:=room j i
        have ge t : t≤τ t := by
          induction t with
          | zero => exact Nat.zero_le _
          | succ t h => have e:=ts t;omega
        exact ⟨C,C0,K,fun t ht=>bd _ (Nat.le_trans ht (ge t))⟩)
      y c Cc cp Cp yAnti (fun t=>positive _) (fun t=>unit _) (fun i j=>T _ _ (oldD i j))
      (fun j=>T _ _ (uL j)) (fun j=>T _ _ (vL j)) (T _ _ zL) (T _ _ zcL) (M _ _ bL)
      yL rat yB (fun i=>T _ _ (oldR i))
      (fun i j ne=>(entry i j ne).elim
        (fun h=>Or.inl (nested_pair_coarse_along (σ:=σ) ss h))
        (fun h=>Or.inr (nested_sharp_along (σ:=σ) ss h)))
      (fun i=>by
        rcases oldF i with ⟨M,M0,maj,sm⟩|⟨r,Rc,Rp,rp,rN,rR,rL⟩
        · exact Or.inl ⟨fun t=>M (τ t),fun t=>M0 _,fun t=>maj _,T _ _ sm⟩
        · exact Or.inr ⟨fun t=>r (τ t),Rc,Rp,fun t=>rp _,fun t=>rN _,T _ _ rR,T _ _ rL⟩)
    let finalσ := fun t=>τ (t+J2+J1)
    have fs : StrictSteps finalσ := by
      intro t
      change τ (t+J2+J1)<τ (t+1+J2+J1)
      rw [show t+1+J2+J1=t+J2+J1+1 by omega]
      exact ts _
    exact ⟨finalσ,fs,weights,fun t i=>le_of_lt (Pw t i),Mw,edges⟩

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
