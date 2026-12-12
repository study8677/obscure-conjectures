import AWGNAlignedTwoHistoricalGuardFamilyCodimSeven
import AWGNAlignedHistoricalOpposedFamilyTerminalSevenHeightEight
import AWGNThreeRayPairsExplicit
import AWGNPositiveCircuitWeightView
import AWGNPhysicalCompactTraceSponsor
import AWGNFourteenthSomeGuardsRetainedAbsorbsLast
import AWGNFourteenthLowSomeGuardsInitialActivation
import AWGNAlignedTwoHistoryArbitraryArityNoSpareLineSeven
import AWGNFourteenthLastDisjointTerminalSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def FourteenthLowFamilyLabelsSevenResidual.RetainedOneDisjointTwoSparesResidual {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (l : Fin 1→Fin B.b) (k : Fin 2→Fin B.b) : Prop :=
    ∃ (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.activatesSomeSites i d) (B.activatesSomeProbes i d))
      (R0 : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.activatesSomeSites j l) (B.activatesSomeProbes j l))
      (time : ∀ t,R0.σ t=L.σ t) (σ : Nat→Nat) (_ : StrictSteps σ)
      (X : HistoricalCompactOn L P.W0 ω v σ)
      (Y : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) P.W0 ω v σ),
      let A := B.activatesSomeSites i d
      let C := B.activatesSomeSites j l
      let τ := fun t=>L.σ (σ t)
      let R' := R0.withExactScheduleSix L.σ time
      let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (L.θ (σ t))
      let V := fun t=>coordinates (fun i=>Z (τ t) (C i)) (R'.θ (σ t))
      let RA := fun t=>orthogonalResidual (fun j=>P.W (τ t) (X.block.p j)) (X.block.hp t) (U t)
      let RB := fun t=>orthogonalResidual (fun j=>P.W (τ t) (Y.block.p j)) (Y.block.hp t) (V t)
      let F' : Fin (2+f)→CentroidBlock m := Fin.addCases (fun a=>B.D (k a)) B.F
      let Raw : Nat→Fin (2+(2+f))→Fin (n+7)→R :=
        fun t=>Fin.addCases (Fin.cases (U t) (fun _ : Fin 1=>V t)) (fun a=>Z (τ t) (F' a))
      let Pr : Nat→Fin (2+(2+f))→Fin (n+7)→R :=
        fun t=>Fin.addCases (Fin.cases (RA t) (fun _ : Fin 1=>RB t)) (fun a=>Z (τ t) (F' a))
      let Z0 : Fin (2+(2+f))→Fin (n+7)→R := Fin.addCases (Fin.cases X.val (fun _ : Fin 1=>Y.val))
        (Fin.addCases (fun u=>v (B.D (k u))) y)
      let Ω : Fin (2+(2+f))→R := Fin.addCases (Fin.cases X.weight (fun _ : Fin 1=>Y.weight))
        (Fin.addCases (fun _ : Fin 2=>0) (fun _ : Fin f=>1))
      (∀ i j,i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Pr t i) (Pr t j)) K) ∧
      ∃ (a : Nat) (I : Fin (a+1)→Fin (2+(2+f))) (c : Fin (a+1)→R),
        1≤a ∧ a≤3 ∧ Function.Injective I ∧ (∀ i,Ω (I i)=0) ∧
        (∀ i,0<c i) ∧ coordinates (fun i=>Z0 (I i)) c=(fun _=>0) ∧
        (∀ j,CoordinateIndependent (fun i=>Z0 (I (omitFamilyIndex j i)))) ∧
        (∀ j,(∀ i,I i≠j)→∀ i,dot (Z0 (I i)) (Z0 j)=0) ∧
        (a=3→∀ j,(∀ i,I i≠j)→0<Ω j ∧ Z0 j=(fun _=>0) ∧ ∀ k,RealConverges (fun t=>Pr t j k) 0) ∧
        (∃ i u,I i=Fin.natAdd 2 (Fin.castAdd f u))

set_option maxHeartbeats 37000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_retained_one_disjoint_two_spares_exclude_pure {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 1→Fin B.b) (li : Function.Injective l) (ij : i≠j)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j=2) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : Fin 1→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (c : Fin 1→R) (cp : ∀ k,0<c k)
    (relB : (P.cov j).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (l k))) c u)))
    (gA : ∀ k,dot (v (B.D (l k))) (P.cov i).pk.val=0)
    (gY : ∀ k u,dot (v (B.D (l k))) (y u)=0)
    (k : Fin 2→Fin B.b) (ki : Function.Injective k) (dk : ∀ u a,d u≠k a) (lk : ∀ u a,l u≠k a)
    (dkOr : ∀ u a,dot (v (B.D (d u))) (v (B.D (k a)))=0)
    (lkOr : ∀ u a,dot (v (B.D (l u))) (v (B.D (k a)))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) ∨
    FourteenthLowFamilyLabelsSevenResidual.RetainedOneDisjointTwoSparesResidual (B:=B) (i:=i) (j:=j) (d:=d) (P:=P) (y:=y) l k := by
  classical
  let P' := P.rebase H.stage.σ H.stage.ss
  have jl : (P'.cov j).pk.weight=0 := jz
  have relB' : (P'.cov j).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (l k))) c u)) := relB
  obtain ⟨J⟩ := B.low_some_guards_initial_activation j i (Ne.symm ij) l li P' jl c cp relB' gA K0
    (fun t=>sp (H.stage.σ t)) y (fun i j=>limit_along_strict_steps _ _ (yl i j) H.stage.σ H.stage.ss) gY
  let L := H.stage.alongSixResidual J.stage.σ J.stage.ss
  let R' := J.stage.unbaseSixResidual (fr:=P.frame) H.stage.σ H.stage.ss
  obtain ⟨σ,ss,⟨X⟩,⟨Y⟩⟩ := two_histories_compact_on_common_tail L R' P.WL H.mem H.inj J.mem J.inj sp ω v P.iw P.iv
  let A := B.activatesSomeSites i d
  let C := B.activatesSomeSites j l
  let E := B.activatesSomeProbes i d
  let F := B.activatesSomeProbes j l
  let EF := joinVectors E F
  let x := X.val
  let q := Y.val
  have dis a b : C a≠A b := Fin.addCases (motive:=fun a=>C a≠A b)
    (fun a=>by simpa only [C,A,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_left] using H.jdis a b)
    (fun k=>by simpa only [C,A,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_right] using H.ddis (l k) (fun u=>dl u k) b) a
  have gl k a : B.D (l k)≠A a := H.ddis (l k) (fun u=>dl u k) a
  have gd k a : B.D (d k)≠C a := Fin.addCases (motive:=fun a=>B.D (d k)≠C a)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_left] using B.da (d k) j a)
    (fun u=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_right] using
      (show B.D (d k)≠B.D (l u) from fun eq=>dl k u (B.di eq))) a
  have probeOr a b : dot (E a) (F b)=0 := by
    refine Fin.addCases (motive:=fun b=>dot (E a) (F b)=0) ?_ ?_ b
    · intro b
      simpa only [F,E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left] using H.pTail a b.succ
    · intro k
      simpa only [F,E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right] using H.pD (l k) (fun u=>dl u k) a (fun u=>cross u k)
  have xd a : dot (F a) x=0 := historical_compact_orthogonal_opposed_guard_family_seven B P A E L σ ss X j l H.jdis gl jz c cp relB sp a
  have yd a : dot (E a) q=0 := historical_compact_orthogonal_opposed_guard_family_seven B P C F R' σ ss Y i d J.jdis gd iz r rp relA sp a
  have efI : CoordinateIndependent EF := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd J.pInd probeOr
  have efW u a : dot (P.W0 u) (EF a)=0 :=
    Fin.addCases (motive:=fun a=>dot (P.W0 u) (EF a)=0)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using H.pW u a)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right,F,P',FourteenthVariableSimplexFrameSevenResidual.rebase] using J.pW u a) a
  have efy a b : dot (EF a) (y b)=0 :=
    Fin.addCases (motive:=fun a=>dot (EF a) (y b)=0)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using H.pY a b)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using J.pY a b) a
  have efx a : dot (EF a) x=0 := Fin.addCases (motive:=fun a=>dot (EF a) x=0)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using X.orthE a)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using xd a) a
  have efq a : dot (EF a) q=0 := Fin.addCases (motive:=fun a=>dot (EF a) q=0)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using yd a)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using Y.orthE a) a

  have dim : ((B.k i+1)+(B.k j+1))+3=7 := by omega
  have time t : R'.σ t=L.σ t := rfl
  let PB : HistoricalCompactOn (R'.withExactScheduleSix L.σ time) P.W0 ω v σ := Y
  have efD a u : dot (EF a) (v (B.D (k u)))=0 := Fin.addCases (motive:=fun a=>dot (EF a) (v (B.D (k u)))=0)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using H.pD (k u) (fun a=>dk a u) a (fun a=>dkOr a u))
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using J.pD (k u) (fun a=>lk a u) a (fun a=>lkOr a u)) a
  have nz u : ∃ j,v (B.D (k u)) j≠0 := by
    apply Classical.byContradiction
    intro no
    let k := k u
    let w : Fin B.b→R := fun u=>if u=k then 1 else 0
    have z j : coordinates (fun u=>v (B.D u)) w j=0 := by
      unfold coordinates
      have h : (fun u=>w u*v (B.D u) j)=(fun _=>0) := by
        funext u
        by_cases e : u=k
        · subst u
          have a : v (B.D k) j=0 := Classical.byContradiction (fun h=>no ⟨j,h⟩)
          rw [a,AwgnFieldToolkit.mul_zero]
        · simp only [w,e,ite_false,AwgnFieldToolkit.zero_mul]
      rw [h,AwgnFieldProjection.finSum_zero]
    have h := B.dd w z k
    simp only [w,ite_true] at h
    grind only

  rcases aligned_two_historical_guard_family_codim_seven L R' time σ ss X PB H.mem J.mem dis
    (fun u=>B.D (k u)) (fun u=>B.dm (k u)) (fun u=>B.dz (k u)) (fun _ _ h=>ki (B.di h))
    (fun u=>H.ddis (k u) (fun a=>dk a u)) (fun u=>J.ddis (k u) (fun a=>lk a u)) nz
    B.F B.fm B.fi H.fdis J.fdis (fun u=>B.df (k u)) y yl dim rfl efI efW efx efq efD efy P.WL sp P.iw P.iv with done|rest
  · exact Or.inl done
  · obtain ⟨rels,a,I,coeff,lo,hi,Ii,Iz,cp,cz,bas,ort,full⟩ := rest
    by_cases used : ∃ i u,I i=Fin.natAdd 2 (Fin.castAdd f u)
    · exact Or.inr (Or.inr ⟨L,R',time,σ,ss,X,PB,rels,a,I,coeff,lo,hi,Ii,Iz,cp,cz,bas,ort,full,used⟩)
    apply Or.inr
    apply Or.inl
    let Vn : Fin (2+(2+f))→Fin (n+7)→R := Fin.addCases (Fin.cases X.val (fun _ : Fin 1=>PB.val))
      (Fin.addCases (fun u=>v (B.D (k u))) y)
    let gn : Fin (2+(2+f))→R := Fin.addCases (Fin.cases X.weight (fun _ : Fin 1=>PB.weight))
      (Fin.addCases (fun _ : Fin 2=>0) (fun _ : Fin f=>1))
    change (∀ i,gn (I i)=0) at Iz
    change coordinates (fun i=>Vn (I i)) coeff=(fun _=>0) at cz
    change (∀ j,CoordinateIndependent (fun i=>Vn (I (omitFamilyIndex j i)))) at bas
    change (∀ j,(∀ i,I i≠j)→∀ i,dot (Vn (I i)) (Vn j)=0) at ort
    have avoid i u : I i≠Fin.natAdd 2 (Fin.castAdd f u) := fun h=>used ⟨i,u,h⟩
    let M := fun k : Fin 2=>Fin.castAdd (2+f) k
    let D := fun k : Fin 2=>Fin.natAdd 2 (Fin.castAdd f k)
    let Fs := fun k : Fin f=>Fin.natAdd 2 (Fin.natAdd 2 k)
    have use i : ∃ k,M k=I i := by
      have e := Iz i
      generalize hi : I i=z at e
      revert e
      refine Fin.addCases (motive:=fun z=>(I i=z)→gn z=0→∃ k,M k=z) ?_ ?_ z hi
      · exact fun k _ _=>⟨k,rfl⟩
      · intro k
        refine Fin.addCases (motive:=fun k=>I i=Fin.natAdd 2 k→gn (Fin.natAdd 2 k)=0→∃ t,M t=Fin.natAdd 2 k) ?_ ?_ k
        · exact fun k h _=>False.elim (avoid i k h)
        · intro k _ h
          have hf : (1:R)=0 := by simpa only [gn,Fin.addCases_right] using h
          grind only
    have wF i k : I i≠Fs k := by
      intro e
      have h := Iz i
      rw [e] at h
      simp only [gn,Fs,Fin.addCases_right] at h
      grind only
    let K' := fun i=>Classical.choose (use i)
    have Kr i := Classical.choose_spec (use i)
    have Ki : Function.Injective K' := fun a b eq=>Ii ((Kr a).symm.trans ((congrArg M eq).trans (Kr b)))
    have au := fin_injective_length_le K' Ki
    have a1 : a=1 := by omega
    subst a
    have surj := fin_self_injection_surjective K' Ki
    let j0 := Classical.choose (surj 0)
    let j1 := Classical.choose (surj 1)
    have ji0 : I j0=M 0 := (Kr j0).symm.trans (congrArg M (Classical.choose_spec (surj 0)))
    have ji1 : I j1=M 1 := (Kr j1).symm.trans (congrArg M (Classical.choose_spec (surj 1)))
    have zz0 : X.weight=0 := by have h:=Iz j0;rw [ji0] at h;exact h
    have zz1 : PB.weight=0 := by have h:=Iz j1;rw [ji1] at h;exact h
    have rew0 : Vn (I j0)=X.val := by rw [ji0];rfl
    have rew1 : Vn (I j1)=PB.val := by rw [ji1];rfl
    have xp : PositivePairCancellation X.val PB.val := by
      let perm : Fin 2→Fin 2 := Fin.cases j0 (fun _=>j1)
      have ne : j0≠j1 := by
        intro eq
        rw [eq,ji1] at ji0
        exact Nat.noConfusion (congrArg (fun k : Fin (2+(2+f))=>k.val) ji0)
      have pi : Function.Injective perm := by
        intro i j h
        have cases : ∀ i : Fin 2,i=0 ∨ i=1 := by decide
        rcases cases i with rfl|rfl <;> rcases cases j with rfl|rfl
        · rfl
        · exact False.elim (ne h)
        · exact False.elim (ne h.symm)
        · rfl
      have eq : (fun i=>Vn (I (perm i)))=Fin.cases X.val (fun _ : Fin 1=>PB.val) := by
        funext i
        refine Fin.cases (motive:=fun i=>Vn (I (perm i))=Fin.cases X.val (fun _ : Fin 1=>PB.val) i)
          rew0 (fun u=>rew1) i
      obtain ⟨c',cp',cz',_⟩ := positive_circuit_reindex (fun i=>Vn (I i)) coeff cp cz bas perm pi
      have hz := eq ▸ cz'
      refine ⟨c' 0,c' 1,cp' 0,cp' 1,fun j=>?_⟩
      have h := congrFun hz j
      rw [awgn_coordinates_two] at h
      exact h
    obtain ⟨r,rp,re⟩ := positive_pair_ratio xp
    have qD u : dot PB.val (v (B.D (k u)))=0 := by
      have h := ort (D u) (fun i=>avoid i u) j1
      rw [rew1] at h
      simpa only [Vn,D,Fin.addCases_right,Fin.addCases_left] using h
    have qY k : dot PB.val (y k)=0 := by
      have h := ort (Fs k) (fun i=>wF i k) j1
      rw [rew1] at h
      simpa only [Vn,Fs,Fin.addCases_right] using h
    have an : ∃ k,X.val k≠0 := by
      apply Classical.byContradiction
      intro no
      have e : X.val=(fun _=>0) := funext (fun k=>Classical.byContradiction (fun h=>no ⟨k,h⟩))
      have h := X.mass
      rw [zz0,e] at h
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at h
      grind only
    have bn : ∃ k,PB.val k≠0 := by
      apply Classical.byContradiction
      intro no
      have e : PB.val=(fun _=>0) := funext (fun k=>Classical.byContradiction (fun h=>no ⟨k,h⟩))
      have h := PB.mass
      rw [zz1,e] at h
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at h
      grind only
    have ps : 0<dot PB.val PB.val := by
      obtain ⟨u,nu⟩ := bn
      have H := AwgnFieldProjection.dot_self_nonneg PB.val
      apply Classical.byContradiction
      intro no
      exact nu (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) u)
    let Head : Fin (((B.k i+1)+(B.k j+1))+1)→Fin (n+7)→R := Fin.cases PB.val EF
    have E0 : CoordinateIndependent Head := independent_orthogonal_cons _ _ ps efI (fun k=>(dot_comm _ _).trans (efq k))
    have HW u a : dot (P.W0 u) (Head a)=0 := Fin.cases (motive:=fun a=>dot (P.W0 u) (Head a)=0) (PB.orthW u) (efW u) a
    have HY a u : dot (Head a) (y u)=0 := Fin.cases (motive:=fun a=>dot (Head a) (y u)=0) (qY u) (fun k=>efy k u) a
    have HD a u : dot (Head a) (v (B.D (k u)))=0 :=
      Fin.cases (motive:=fun a=>dot (Head a) (v (B.D (k u)))=0) (qD u) (fun a=>efD a u) a
    have ra : X.val=(fun j=> -(r*PB.val j)) := by funext j;have E:=re j;grind only
    have rel := rels (M 0) (M 1) (fun e=>Nat.noConfusion (congrArg (fun v : Fin (2+(2+f))=>v.val) e))
    exact aligned_historical_heads_opposed_with_guard_family_terminal_seven_height_eight L R' time σ ss X PB 0
      H.mem J.mem H.inj J.inj (fun i j=>Ne.symm (dis j i))
      (fun u=>B.D (k u)) (fun u=>B.dm (k u)) (fun u=>B.dz (k u)) (fun u=>H.ddis (k u) (fun a=>dk a u))
      (fun u=>J.ddis (k u) (fun a=>lk a u)) (fun _ _ h=>ki (B.di h))
      (fun u w ne=>B.doff (k u) (k w) (fun h=>ne (ki h))) K0 sp P.WL P.iw P.iv
      r rp zz0 zz1 ra an bn E0 HW HD (independent_injective_owner_subframe _ B.dd k (fun _ _ h=>ki h))
      (by omega) B.F B.fm H.fdis J.fdis (fun u j=>Ne.symm (B.df (k j) u)) y yl HY rel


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
