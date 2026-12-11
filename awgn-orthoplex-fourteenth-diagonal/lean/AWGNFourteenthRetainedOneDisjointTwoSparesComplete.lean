import AWGNAlignedHistoricalAbsorbGuardFamilyWithSpareSevenHeightEight
import AWGNHistoricalCompactAsGuardSponsor
import AWGNAlignedTwoHistoricalGuardFamilyCodimSeven
import AWGNAlignedHistoricalAbsorbGuardFamilyTerminalSevenHeightEight
import AWGNAlignedHistoricalGuardFamilyFullTerminalSevenHeightEight
import AWGNAlignedHistoricalGuardFamilyWithSpareTerminalSevenHeightEight
import AWGNPhysicalCompactTraceSponsor
import AWGNTwoHeadGuardCircuitWeightSplit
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

set_option maxHeartbeats 37000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_retained_one_disjoint_two_spares_complete {m n f h : Nat} {base : List (CentroidBlock m)}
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
    (∃ g : Nat, 0<g ∧ Nonempty (DependentSizedSubtargetWitness g (fun D=>D∈base) Z B.F (f+1))) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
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
  · exact Or.inl ⟨4,by omega,done⟩
  · obtain ⟨rels,a,I,coeff,lo,hi,Ii,Iz,cpos,cz,bas,ort,full⟩ := rest
    by_cases used : ∃ i u,I i=Fin.natAdd 2 (Fin.castAdd f u)
    · let Vn : Fin (2+(2+f))→Fin (n+7)→R := Fin.addCases (Fin.cases X.val (fun _ : Fin 1=>PB.val))
        (Fin.addCases (fun u=>v (B.D (k u))) y)
      let Ω : Fin (2+(2+f))→R := Fin.addCases (Fin.cases X.weight (fun _ : Fin 1=>PB.weight))
        (Fin.addCases (fun _ : Fin 2=>0) (fun _ : Fin f=>1))
      change (∀ a,Ω (I a)=0) at Iz
      change coordinates (fun a=>Vn (I a)) coeff=(fun _=>0) at cz
      change (∀ j,CoordinateIndependent (fun a=>Vn (I (omitFamilyIndex j a)))) at bas
      change (∀ j,(∀ a,I a≠j)→∀ a,dot (Vn (I a)) (Vn j)=0) at ort
      let G := fun u=>v (B.D (k u))
      let AA : Fin 2→Fin (n+7)→R := Fin.cases X.val (fun _ : Fin 1=>PB.val)
      let w := extendRegularWeight I coeff
      let XX (j : Fin 2) := Fin.castAdd (2+f) j
      let GG (u : Fin 2) := Fin.natAdd 2 (Fin.castAdd f u)
      let FF (u : Fin f) := Fin.natAdd 2 (Fin.natAdd 2 u)
      have GI : CoordinateIndependent G := independent_injective_owner_subframe _ B.dd k (fun _ _ h=>ki h)
      obtain ⟨w0,wf,wg,head,_,wm,wo,wb⟩ := two_head_guard_circuit_weight_split AA G y
        (Fin.cases X.weight (fun _ : Fin 1=>PB.weight)) GI I Ii coeff cpos Iz cz bas ort used
      let τ := fun t=>L.σ (σ t)
      have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
      have cross_trace {a z b : Nat} {M : Fin a→CentroidBlock m} {E0 : Fin z→Fin (n+7)→R}
          (u : Fin B.q) (ds : Fin b→Fin B.b) (r : Fin b→R) (rp : ∀ k,0<r k)
          (uz : (P.cov u).pk.weight=0)
          (eq : (P.cov u).pk.val=(fun j=> -(coordinates (fun k=>v (B.D (ds k))) r j)))
          (sep : ∀ i j,B.A u i≠M j) (gs : ∀ k j,B.D (ds k)≠M j)
          {δ : Nat→Nat} (ss' : StrictSteps δ) {α : Nat→Fin a→R}
          (ap : ∀ t i,0≤α t i) (am : ∀ t,finSum (α t)=1) {w : R} {x : Fin (n+7)→R}
          (T : PhysicalCompactTrace P.frame M E0 P.W0 ω v (fun t=>τ (δ t)) α w x) :
          ∀ j,dot (B.activatesSomeProbes u ds j) x=0 := by
        let G := fun k=>v (B.D (ds k))
        let Q := coordinates G r
        let S0 := HistoricalGuardSponsor.ofCover (P.cov u).pk (B.am u) sp Q 1
          (by grind only) uz (by simpa only [Lean.Grind.Semiring.one_mul] using eq)
        let S1 := S0.along (fun t=>τ (δ t)) (strict_steps_compose_sequences τ δ ts ss')
        have gp k : dot (G k) x≤0 := T.polar _ (B.dm (ds k)) (gs k) (B.dz (ds k))
        have pQ : dot Q x≤0 := by
          change dot (coordinates G r) x≤0
          rw [dot_comm,AwgnFieldProjection.dot_coordinates]
          refine AwgnFieldProjection.finSum_nonpos _ (fun k=>?_)
          rw [dot_comm x]
          simpa only [AwgnFieldToolkit.mul_zero] using AwgnFieldToolkit.mul_le_mul_of_nonneg_left (gp k) (le_of_lt (rp k))
        have dQ : dot Q x=0 := T.noReturnFromSponsor sp Q S1 sep pQ
        have guard k : dot (G k) x=0 := by
          have rr : dot x (P.cov u).pk.val≤0 := by
            rw [eq]
            have E : (fun j=> -(coordinates G r j))=(fun j=>(-1:R)*Q j) := by funext j;dsimp [Q];grind only
            rw [show (fun j=> -(coordinates (fun k=>v (B.D (ds k))) r j))=(fun j=> -(coordinates G r j)) from rfl,E,
              dot_scale_right_real,dot_comm x Q,dQ,AwgnFieldToolkit.mul_zero]
            grind only
          exact polar_guard_blocks_every_positive_coordinate G r x (P.cov u).pk.val
            (fun k=>le_of_lt (rp k)) eq gp rr k (rp k)
        have raw i : dot (v (B.A u i)) x=0 := T.orthogonalPositiveCore _ (B.am u) (B.az u) sep (B.l u) (B.lp u) (B.lz u) i
        intro j
        refine Fin.addCases (motive:=fun j=>dot (B.activatesSomeProbes u ds j) x=0) ?_ ?_ j
        · intro j;simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left] using raw j.succ
        · intro j;simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right] using guard j
      let α := w (XX 0)
      let β := w (XX 1)
      by_cases absent : ¬(∀ u,0<w (GG u))
      · obtain ⟨u,nu⟩ := Classical.not_forall.mp absent
        have zU : w (GG u)=0 := by have h:=w0 (GG u);grind only
        by_cases two : 0<α ∧ 0<β
        · obtain ⟨ix,z,hz⟩ := used
          have wa := (positive_circuit_weight_view Vn I Ii coeff cpos cz bas ort).2.2.1
          have zp : 0<w (GG z) := (wa _).2 ⟨ix,hz⟩
          have ne : z≠u := by intro h;rw [h,zU] at zp;grind only
          let Q : Fin 1→Fin (n+7)→R := fun _=>G z
          let D : Fin 1→CentroidBlock m := fun _=>B.D (k z)
          let T : Fin 2→Fin (2+(2+f)) := Fin.cases (XX 1) (fun _=>GG z)
          have Tv : (fun k=>Vn (T k))=Fin.cases PB.val Q := by
            funext i
            refine Fin.cases (motive:=fun i=>Vn (T i)=Fin.cases PB.val Q i) rfl ?_ i
            intro i;simp only [Vn,T,GG,G,Q,Fin.addCases_left,Fin.addCases_right,Fin.cases_succ]
          have Ti : Function.Injective T := by
            intro a b h
            have all : ∀ i : Fin 2,i=0 ∨ i=1 := by decide
            rcases all a with rfl|rfl <;> rcases all b with rfl|rfl
            · rfl
            · have v := congrArg (fun p : Fin (2+(2+f))=>p.val) h
              change 1=2+z.val at v
              omega
            · have v := congrArg (fun p : Fin (2+(2+f))=>p.val) h
              change 2+z.val=1 at v
              omega
            · rfl
          have Tin k : 0<w (T k) := Fin.cases (motive:=fun k=>0<w (T k)) two.2 (fun _=>zp) k
          have sep k : T k≠XX 0 := by
            refine Fin.cases (motive:=fun k=>T k≠XX 0) (fun h=>Nat.noConfusion (congrArg (fun p : Fin (2+(2+f))=>p.val) h)) ?_ k
            intro a h
            have v := congrArg (fun p : Fin (2+(2+f))=>p.val) h
            change 2+z.val=0 at v
            omega
          have DInd : CoordinateIndependent (Fin.cases PB.val Q) := Tv ▸ wb T Ti Tin _ two.1 sep
          let BB : Fin (((B.k i+1)+(B.k j+1))+1)→Fin (n+7)→R := Fin.cases PB.val (joinVectors E F)
          let head := joinVectors BB Q
          have hInd : CoordinateIndependent head := by
            let base := joinVectors (Fin.cases PB.val Q) EF
            have bI : CoordinateIndependent base := AwgnFieldProjection.independent_orthogonal_join _ _ DInd efI
              (fun i j=>Fin.cases (motive:=fun i=>dot (Fin.cases PB.val Q i) (EF j)=0)
                ((dot_comm _ _).trans (efq j)) (fun _=>(dot_comm _ _).trans (efD j z)) i)
            let d0 := (B.k i+1)+(B.k j+1)
            intro w hw u
            let B0 : Fin 2→R := Fin.cases (w (Fin.castAdd 1 (0:Fin (d0+1)))) (fun j=>w (Fin.natAdd (d0+1) j))
            let B1 : Fin d0→R := fun j=>w (Fin.castAdd 1 j.succ)
            let C := Fin.addCases (motive:=fun _=>R) B0 B1
            have C0 j : coordinates base C j=0 := by
              have h : coordinates head w j=0 := hw j
              have l := AwgnFieldProjection.join_coordinates (Fin.cases PB.val Q) EF C j
              have r := AwgnFieldProjection.join_coordinates BB Q w j
              change coordinates base C j=_ at l
              change coordinates head w j=_ at r
              rw [l]
              rw [r] at h
              have LC : (fun k=>C (Fin.castAdd d0 k))=B0 := funext (fun i=>Fin.addCases_left i)
              have RC : (fun k=>C (Fin.natAdd 2 k))=B1 := funext (fun i=>Fin.addCases_right i)
              rw [LC,RC]
              have ec : coordinates (Fin.cases PB.val Q) B0 j=
                  w (Fin.castAdd 1 (0:Fin (d0+1)))*PB.val j+coordinates Q (fun k=>w (Fin.natAdd (d0+1) k)) j := by
                change finSum _=_
                rw [AwgnFieldProjection.finSum_succ]
                rfl
              have eb : coordinates BB (fun k=>w (Fin.castAdd 1 k)) j=
                  w (Fin.castAdd 1 (0:Fin (d0+1)))*PB.val j+coordinates EF B1 j := by
                change finSum _=_
                rw [AwgnFieldProjection.finSum_succ]
                rfl
              rw [ec]
              rw [eb] at h
              let u0 := w (Fin.castAdd 1 (0:Fin (d0+1)))*PB.val j
              let u1 := coordinates EF B1 j
              let u2 := coordinates Q (fun k=>w (Fin.natAdd (d0+1) k)) j
              change u0+u2+u1=0
              change u0+u1+u2=0 at h
              grind only
            have Czero := bI C C0
            refine Fin.addCases (motive:=fun u=>w u=0) ?_ ?_ u
            · intro j
              refine Fin.cases (motive:=fun j=>w (Fin.castAdd 1 j)=0) ?_ ?_ j
              · exact Czero (Fin.castAdd d0 (0:Fin 2))
              · intro k
                simpa only [C,B1,Fin.addCases_right] using Czero (Fin.natAdd 2 k)
            · intro k
              simpa only [C,B0,Fin.addCases_left,Fin.cases_succ] using Czero (Fin.castAdd d0 k.succ)
          have qY j : dot PB.val (y j)=0 := by
            have h := wo (XX 1) (FF j) two.2 (wf j)
            simpa only [XX,FF,AA,Fin.addCases_left,Fin.addCases_right,
              show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using h
          have qD : dot PB.val (G u)=0 := by
            have h := wo (XX 1) (GG u) two.2 zU
            simpa only [XX,GG,AA,G,Fin.addCases_left,Fin.addCases_right,
              show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using h
          have gD : dot (G z) (G u)=0 := by
            have h := wo (GG z) (GG u) zp zU
            simpa only [GG,G,Fin.addCases_left,Fin.addCases_right] using h
          have hy a j : dot (head a) (y j)=0 := Fin.addCases (motive:=fun a=>dot (head a) (y j)=0)
            (fun a=>by simpa only [head,BB,joinVectors,Fin.addCases_left] using
              (Fin.cases (motive:=fun a=>dot (Fin.cases PB.val EF a) (y j)=0) (qY j) (fun b=>efy b j) a))
            (fun k=>by simpa only [head,joinVectors,Q,G,GG,FF,Fin.addCases_left,Fin.addCases_right] using wo (GG z) (FF j) zp (wf j)) a
          have hd a : dot (head a) (G u)=0 := Fin.addCases (motive:=fun a=>dot (head a) (G u)=0)
            (fun a=>by simpa only [head,BB,joinVectors,Fin.addCases_left] using
              (Fin.cases (motive:=fun a=>dot (Fin.cases PB.val EF a) (G u)=0) qD (fun b=>efD b u) a))
            (fun k=>by simpa only [head,joinVectors,Fin.addCases_right,Q] using gD) a
          have hw j a : dot (P.W0 j) (head a)=0 := Fin.addCases (motive:=fun a=>dot (P.W0 j) (head a)=0)
            (fun a=>by simpa only [head,BB,joinVectors,Fin.addCases_left] using
              (Fin.cases (motive:=fun a=>dot (P.W0 j) (Fin.cases PB.val EF a)=0) (PB.orthW j) (efW j) a))
            (fun _=>by
              simp only [head,joinVectors,Fin.addCases_right,Q,G]
              have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
              exact geo.2.1 _ (B.dm (k z)) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
                (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm (k z))) j) a
          let χ := w (GG z)
          have mass p : coordinates G (fun k=>w (GG k)) p=χ*G z p := by
            rw [awgn_coordinates_two]
            have both : ∀ j : Fin 2,j=0 ∨ j=1 := by decide
            rcases both z with rfl|rfl <;> rcases both u with rfl|rfl
            · exact False.elim (ne rfl)
            · rw [zU,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero]
            · rw [zU,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add]
            · exact False.elim (ne rfl)
          let γ : Fin 1→R := fun _=>χ/α
          have gp k : 0<γ k := (dual_positive_quantities_nonzero _ _ zp two.1).2.2.2
          have rp' : 0<β/α := (dual_positive_quantities_nonzero _ _ two.2 two.1).2.2.2
          have eq : X.val=(fun j=> -((β/α)*PB.val j+coordinates Q γ j)) := by
            funext j
            have m := wm j
            change α*X.val j+β*PB.val j+coordinates G (fun k=>w (GG k)) j=0 at m
            rw [mass] at m
            have h := awgn_normalize_quad α β χ 0 (X.val j) (PB.val j) (G z j) 0 two.1 (by grind only)
            simp only [coordinates,γ,Q,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
            grind only
          have nonzero (x : Fin (n+7)→R) (m : coordSize x=1) : ∃ j,x j≠0 := by
            apply Classical.byContradiction
            intro no
            have e : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>no ⟨j,h⟩))
            rw [e] at m
            simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
            grind only
          have ax : coordSize X.val=1 := by have h:=X.mass;have z : X.weight=0 := wg 0 two.1;rw [z,AwgnFieldToolkit.zero_add] at h;exact h
          have bx : coordSize PB.val=1 := by have h:=PB.mass;have z : PB.weight=0 := wg 1 two.2;rw [z,AwgnFieldToolkit.zero_add] at h;exact h
          have rel := rels (XX 0) (XX 1) (fun e=>Nat.noConfusion (congrArg (fun v : Fin (2+(2+f))=>v.val) e))
          have spareInd : CoordinateIndependent (fun _ : Fin 1=>G u) :=
            independent_injective_owner_subframe G GI (fun _ : Fin 1=>u) (fun _ _ _=>Subsingleton.elim _ _)
          exact Or.inr (Or.inr (aligned_historical_heads_guard_family_with_spare_terminal_seven_height_eight L R' time σ ss X PB
            H.mem J.mem H.inj J.inj (fun i j=>Ne.symm (dis j i)) D (fun _=>B.dm (k z)) (fun _=>B.dz (k z))
            (fun _=>H.ddis (k z) (fun a=>dk a z)) (fun _=>J.ddis (k z) (fun a=>lk a z)) (fun _ _ _=>Subsingleton.elim _ _) 0
            sp P.WL P.iw P.iv (β/α) γ rp' gp (wg 0 two.1) (wg 1 two.2) eq (nonzero _ ax) (nonzero _ bx) hInd hw
            (B.D (k u)) (B.dm (k u)) (B.dz (k u)) (H.ddis (k u) (fun a=>dk a u)) (J.ddis (k u) (fun a=>lk a u))
            (fun _ e=>ne (ki (B.di e.symm))) spareInd hd (by omega) B.F B.fm H.fdis J.fdis
            (fun j _=>Ne.symm (B.df (k z) j)) (B.df (k u)) y yl hy rel))
        · obtain ⟨ix,z,hz⟩ := used
          have wa := (positive_circuit_weight_view Vn I Ii coeff cpos cz bas ort).2.2.1
          have zp : 0<w (GG z) := (wa _).2 ⟨ix,hz⟩
          have ne : z≠u := by intro h;rw [h,zU] at zp;grind only
          let D : Fin 1→CentroidBlock m := fun _=>B.D (k z)
          have GI1 : CoordinateIndependent (fun _ : Fin 1=>G z) :=
            independent_injective_owner_subframe G GI (fun _ : Fin 1=>z) (fun _ _ _=>Subsingleton.elim _ _)
          have gy j : dot (G z) (y j)=0 := by
            simpa only [GG,FF,G,Fin.addCases_left,Fin.addCases_right] using wo (GG z) (FF j) zp (wf j)
          have gu : dot (G z) (G u)=0 := by
            simpa only [GG,G,Fin.addCases_left,Fin.addCases_right] using wo (GG z) (GG u) zp zU
          have mass p : coordinates G (fun k=>w (GG k)) p=w (GG z)*G z p := by
            rw [awgn_coordinates_two]
            have both : ∀ j : Fin 2,j=0 ∨ j=1 := by decide
            rcases both z with rfl|rfl <;> rcases both u with rfl|rfl
            · exact False.elim (ne rfl)
            · rw [zU,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero]
            · rw [zU,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add]
            · exact False.elim (ne rfl)
          let RR := R'.withExactScheduleSix L.σ time
          rcases head with ha|ha
          · have q := w0 (XX 1)
            have qb : β=0 := by
              change 0≤β at q
              have hα : 0<α := ha
              have hn : ¬0<β := fun hβ=>two ⟨hα,hβ⟩
              grind only
            let r₀ := w (GG z)/α
            have rp₀ : 0<r₀ := (dual_positive_quantities_nonzero _ _ zp ha).2.2.2
            have eq₀ : X.val=(fun j=> -(r₀*G z j)) := by
              funext j
              have h := wm j
              change α*X.val j+β*PB.val j+coordinates G (fun k=>w (GG k)) j=0 at h
              rw [mass,qb,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at h
              have hh : α*X.val j+w (GG z)*G z j+0*0+0*0=0 := by
                simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] using h
              have h' := awgn_normalize_quad α (w (GG z)) 0 0 (X.val j) (G z j) 0 0 ha hh
              apply awgn_add_eq_zero_negative
              simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using h' 
            have wZ : X.weight=0 := wg 0 ha
            let Sp := X.asGuardSponsor H.mem (G z) r₀ rp₀ wZ eq₀
            have qD : dot (G z) PB.val=0 := by
              have e := wo (GG z) (XX 1) zp qb
              simpa only [AA,G,GG,XX,Fin.addCases_left,Fin.addCases_right,
                show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using e
            let Owner : Fin (((B.k i+1)+1)+1)→CentroidBlock m := Fin.addCases (m:= (B.k i+1)+1) (n:=1) A D
            have sepO p (pa : ∀ a,p≠A a) (pd : p≠D 0) a : p≠Owner a :=
              Fin.addCases (motive:=fun a=>p≠Owner a) (fun a=>by simpa only [Owner,Fin.addCases_left] using pa a)
                (fun (b : Fin 1)=>by rw [show b=0 from Subsingleton.elim _ _];simpa only [Owner,Fin.addCases_right] using pd) a
            have sepA p (pa : ∀ a,p≠Owner a) (pu : p≠B.D (k u)) a : p≠appendReservedOwner Owner (B.D (k u)) a :=
              Fin.addCases (motive:=fun a=>p≠appendReservedOwner Owner (B.D (k u)) a)
                (fun a=>by simpa only [append_reserved_owner_left] using pa a)
                (fun b=>by simpa only [append_reserved_owner_right] using pu) a
            have sepC p (pc : ∀ a,p≠C a) (pu : p≠B.D (k u)) a : p≠appendReservedOwner C (B.D (k u)) a :=
              Fin.addCases (motive:=fun a=>p≠appendReservedOwner C (B.D (k u)) a)
                (fun a=>by simpa only [append_reserved_owner_left] using pc a)
                (fun b=>by simpa only [append_reserved_owner_right] using pu) a
            have crossLast {δ : Nat→Nat} (ds : StrictSteps δ)
                {coeffs : Nat→Fin (((B.k j+1)+1)+1)→R}
                (_ap : ∀ t i,0≤coeffs t i) (_am : ∀ t,finSum (coeffs t)=1) {v₀ : R} {x : Fin (n+7)→R}
                (tr : PhysicalCompactTrace P.frame (appendReservedOwner C (B.D (k u)))
                  (joinVectors F (fun _ : Fin 1=>v (B.D (k u)))) P.W0 ω v (fun t=>τ (δ t)) coeffs v₀ x) :
                ∀ a,dot (joinVectors E (fun _ : Fin 1=>G z) a) x=0 := by
              have oe := cross_trace i d r rp iz relA
                (fun b=>sepC _ (J.jdis b) (Ne.symm (B.da _ _ _)))
                (fun b=>sepC _ (gd b) (fun h=>dk b u (B.di h))) ds _ap _am tr
              have zsep := sepC (B.D (k z)) (J.ddis _ (fun a=>lk a z)) (fun h=>ne (ki (B.di h)))
              have gzero : dot (G z) x=0 := tr.noReturnFromSponsor sp _ (Sp.along δ ds)
                (fun a=>sepC _ (fun b=>Ne.symm (dis b a)) (fun eq=>H.ddis _ (fun b=>dk b u) a eq.symm))
                (tr.polar _ (B.dm _) zsep (B.dz _))
              exact fun a=>Fin.addCases (m:=(B.k i+1)) (n:=1) (motive:=fun a=>dot (joinVectors E (fun _ : Fin 1=>G z) a) x=0)
                (fun b=>by simpa only [joinVectors,Fin.addCases_left] using oe b)
                (fun b=>by simpa only [joinVectors,Fin.addCases_right] using gzero) a
            rcases aligned_historical_absorb_guard_family_with_spare_seven_height_eight
              L RR (fun _=>rfl) σ ss X PB H.mem J.mem H.inj J.inj dis
              D (fun _=>B.dm _) (fun _=>B.dz _) (fun _=>H.ddis _ (fun a=>dk a z)) (fun _=>J.ddis _ (fun a=>lk a z))
              GI1 (fun _ _ _=>Subsingleton.elim _ _) B.F B.fm B.fi H.fdis J.fdis (fun _=>B.df _) y yl
              (B.D (k u)) (B.dm _) (B.dz _) (nz u) (H.ddis _ (fun a=>dk a u)) (J.ddis _ (fun a=>lk a u))
              (fun _ eq=>ne (ki (B.di eq.symm))) (B.df _)
              (fun a=>H.pD _ (fun t=>dk t u) a (fun t=>dkOr t u))
              (fun a=>J.pD _ (fun t=>lk t u) a (fun t=>lkOr t u)) (fun _=>gu)
              (by omega) H.pInd J.pInd probeOr H.pW J.pW
              (fun a _=>H.pD _ (fun t=>dk t z) a (fun t=>dkOr t z))
              (fun a _=>J.pD _ (fun t=>lk t z) a (fun t=>lkOr t z))
              H.pY J.pY (fun _=>gy) yd (fun _=>qD) P.WL K0 sp P.iw P.iv
              (fun _=>r₀) (fun _=>rp₀) wZ
              (by simpa only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] using eq₀)
              (fun {_} ds {_} ap am {_} {_} tr=>cross_trace j l c cp jz relB
                (fun b=>sepO _ (H.jdis b) (Ne.symm (B.da _ _ _)))
                (fun b=>sepO _ (gl b) (fun h=>lk b z (B.di h))) ds ap am tr)
              (fun {_} ds {_} ap am {_} {_} tr=>cross_trace j l c cp jz relB
                (fun b=>sepA _ (sepO _ (H.jdis b) (Ne.symm (B.da _ _ _))) (Ne.symm (B.da _ _ _)))
                (fun b=>sepA _ (sepO _ (gl b) (fun h=>lk b z (B.di h))) (fun h=>lk b u (B.di h))) ds ap am tr)
              crossLast with win|two|one
            · exact Or.inl ⟨3,by omega,win⟩
            · exact Or.inr (Or.inl two)
            · exact Or.inr (Or.inr one)

          · have q := w0 (XX 0)
            have qb : α=0 := by
              change 0≤α at q
              have hβ : 0<β := ha
              have hn : ¬0<α := fun hα=>two ⟨hα,hβ⟩
              grind only
            let r₀ := w (GG z)/β
            have rp₀ : 0<r₀ := (dual_positive_quantities_nonzero _ _ zp ha).2.2.2
            have eq₀ : PB.val=(fun ξ=> -(r₀*G z ξ)) := by
              funext ξ
              have h := wm ξ
              change α*X.val ξ+β*PB.val ξ+coordinates G (fun k=>w (GG k)) ξ=0 at h
              rw [mass,qb,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] at h
              have hh : β*PB.val ξ+w (GG z)*G z ξ+0*0+0*0=0 := by
                simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] using h
              have h' := awgn_normalize_quad β (w (GG z)) 0 0 (PB.val ξ) (G z ξ) 0 0 ha hh
              apply awgn_add_eq_zero_negative
              simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using h' 
            have wZ : PB.weight=0 := wg 1 ha
            let Sp := PB.asGuardSponsor J.mem (G z) r₀ rp₀ wZ eq₀
            have qD : dot (G z) X.val=0 := by
              have e := wo (GG z) (XX 0) zp qb
              simpa only [AA,G,GG,XX,Fin.addCases_left,Fin.addCases_right,
                Fin.cases_zero] using e
            let Owner : Fin (((B.k j+1)+1)+1)→CentroidBlock m := Fin.addCases (m:= (B.k j+1)+1) (n:=1) C D
            have sepO p (pa : ∀ a,p≠C a) (pd : p≠D 0) a : p≠Owner a :=
              Fin.addCases (motive:=fun a=>p≠Owner a) (fun a=>by simpa only [Owner,Fin.addCases_left] using pa a)
                (fun (b : Fin 1)=>by rw [show b=0 from Subsingleton.elim _ _];simpa only [Owner,Fin.addCases_right] using pd) a
            have sepA p (pa : ∀ a,p≠Owner a) (pu : p≠B.D (k u)) a : p≠appendReservedOwner Owner (B.D (k u)) a :=
              Fin.addCases (motive:=fun a=>p≠appendReservedOwner Owner (B.D (k u)) a)
                (fun a=>by simpa only [append_reserved_owner_left] using pa a)
                (fun b=>by simpa only [append_reserved_owner_right] using pu) a
            have sepC p (pc : ∀ a,p≠A a) (pu : p≠B.D (k u)) a : p≠appendReservedOwner A (B.D (k u)) a :=
              Fin.addCases (motive:=fun a=>p≠appendReservedOwner A (B.D (k u)) a)
                (fun a=>by simpa only [append_reserved_owner_left] using pc a)
                (fun b=>by simpa only [append_reserved_owner_right] using pu) a
            have crossLast {δ : Nat→Nat} (ds : StrictSteps δ)
                {coeffs : Nat→Fin (((B.k i+1)+1)+1)→R}
                (_ap : ∀ t i,0≤coeffs t i) (_am : ∀ t,finSum (coeffs t)=1) {v₀ : R} {x : Fin (n+7)→R}
                (tr : PhysicalCompactTrace P.frame (appendReservedOwner A (B.D (k u)))
                  (joinVectors E (fun _ : Fin 1=>v (B.D (k u)))) P.W0 ω v (fun t=>τ (δ t)) coeffs v₀ x) :
                ∀ a,dot (joinVectors F (fun _ : Fin 1=>G z) a) x=0 := by
              have oe := cross_trace j l c cp jz relB
                (fun b=>sepC _ (H.jdis b) (Ne.symm (B.da _ _ _)))
                (fun b=>sepC _ (gl b) (fun h=>lk b u (B.di h))) ds _ap _am tr
              have zsep := sepC (B.D (k z)) (H.ddis _ (fun a=>dk a z)) (fun h=>ne (ki (B.di h)))
              have gzero : dot (G z) x=0 := tr.noReturnFromSponsor sp _ (Sp.along δ ds)
                (fun a=>sepC _ (fun b=>Ne.symm ((fun b a=>Ne.symm (dis a b)) b a)) (fun eq=>J.ddis _ (fun b=>lk b u) a eq.symm))
                (tr.polar _ (B.dm _) zsep (B.dz _))
              exact fun a=>Fin.addCases (m:=(B.k j+1)) (n:=1) (motive:=fun a=>dot (joinVectors F (fun _ : Fin 1=>G z) a) x=0)
                (fun b=>by simpa only [joinVectors,Fin.addCases_left] using oe b)
                (fun b=>by simpa only [joinVectors,Fin.addCases_right] using gzero) a
            rcases aligned_historical_absorb_guard_family_with_spare_seven_height_eight
              RR L (fun _=>rfl) σ ss PB X J.mem H.mem J.inj H.inj (fun b a=>Ne.symm (dis a b))
              D (fun _=>B.dm _) (fun _=>B.dz _) (fun _=>J.ddis _ (fun a=>lk a z)) (fun _=>H.ddis _ (fun a=>dk a z))
              GI1 (fun _ _ _=>Subsingleton.elim _ _) B.F B.fm B.fi J.fdis H.fdis (fun _=>B.df _) y yl
              (B.D (k u)) (B.dm _) (B.dz _) (nz u) (J.ddis _ (fun a=>lk a u)) (H.ddis _ (fun a=>dk a u))
              (fun _ eq=>ne (ki (B.di eq.symm))) (B.df _)
              (fun a=>J.pD _ (fun t=>lk t u) a (fun t=>lkOr t u))
              (fun a=>H.pD _ (fun t=>dk t u) a (fun t=>dkOr t u)) (fun _=>gu)
              (by omega) J.pInd H.pInd (fun a b=>(dot_comm _ _).trans (probeOr b a)) J.pW H.pW
              (fun a _=>J.pD _ (fun t=>lk t z) a (fun t=>lkOr t z))
              (fun a _=>H.pD _ (fun t=>dk t z) a (fun t=>dkOr t z))
              J.pY H.pY (fun _=>gy) xd (fun _=>qD) P.WL K0 sp P.iw P.iv
              (fun _=>r₀) (fun _=>rp₀) wZ
              (by simpa only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] using eq₀)
              (fun {_} ds {_} ap am {_} {_} tr=>cross_trace i d r rp iz relA
                (fun b=>sepO _ (J.jdis b) (Ne.symm (B.da _ _ _)))
                (fun b=>sepO _ (gd b) (fun h=>dk b z (B.di h))) ds ap am tr)
              (fun {_} ds {_} ap am {_} {_} tr=>cross_trace i d r rp iz relA
                (fun b=>sepA _ (sepO _ (J.jdis b) (Ne.symm (B.da _ _ _))) (Ne.symm (B.da _ _ _)))
                (fun b=>sepA _ (sepO _ (gd b) (fun h=>dk b z (B.di h))) (fun h=>dk b u (B.di h))) ds ap am tr)
              crossLast with win|two|one
            · exact Or.inl ⟨3,by omega,win⟩
            · exact Or.inr (Or.inl two)
            · exact Or.inr (Or.inr one)

      have all : ∀ u,0<w (GG u) := Classical.byContradiction absent
      by_cases two : 0<α ∧ 0<β
      · let D := fun u=>B.D (k u)
        let T : Fin 3→Fin (2+(2+f)) := Fin.cases (XX 1) GG
        have Tv : (fun k=>Vn (T k))=Fin.cases PB.val G := by
          funext i
          refine Fin.cases (motive:=fun i=>Vn (T i)=Fin.cases PB.val G i) rfl ?_ i
          intro i;simp only [Vn,T,GG,G,Fin.addCases_left,Fin.addCases_right,Fin.cases_succ]
        have Tval k : (T k).val=k.val+1 := by
          refine Fin.cases (motive:=fun k=>(T k).val=k.val+1) rfl ?_ k
          intro k; simp only [T,GG,Fin.cases_succ,Fin.val_natAdd,Fin.val_castAdd,Fin.val_succ];omega
        have Ti : Function.Injective T := by
          intro a b h;apply Fin.ext
          have e := congrArg Fin.val h
          rw [Tval,Tval] at e
          omega
        have sep k : T k≠XX 0 := by
          intro e
          have h := congrArg Fin.val e
          rw [Tval] at h
          change k.val+1=0 at h
          omega
        have Tin k : 0<w (T k) := Fin.cases (motive:=fun k=>0<w (T k)) two.2 (fun i=>all i) k
        have DInd : CoordinateIndependent (Fin.cases PB.val G) := Tv ▸ wb T Ti Tin _ two.1 sep
        let BB : Fin (((B.k i+1)+(B.k j+1))+1)→Fin (n+7)→R := Fin.cases PB.val (joinVectors E F)
        let head := joinVectors BB G
        have hInd : CoordinateIndependent head := by
          let base := joinVectors (Fin.cases PB.val G) EF
          have bI : CoordinateIndependent base := AwgnFieldProjection.independent_orthogonal_join _ _ DInd efI
            (fun i j=>Fin.cases (motive:=fun i=>dot (Fin.cases PB.val G i) (EF j)=0)
              ((dot_comm _ _).trans (efq j)) (fun u=>(dot_comm _ _).trans (efD j u)) i)
          let d0 := (B.k i+1)+(B.k j+1)
          intro w hw u
          let B0 : Fin 3→R := Fin.cases (w (Fin.castAdd 2 (0:Fin (d0+1)))) (fun j=>w (Fin.natAdd (d0+1) j))
          let B1 : Fin d0→R := fun j=>w (Fin.castAdd 2 j.succ)
          let C := Fin.addCases (motive:=fun _=>R) B0 B1
          have C0 j : coordinates base C j=0 := by
            have h : coordinates head w j=0 := hw j
            have l := AwgnFieldProjection.join_coordinates (Fin.cases PB.val G) EF C j
            have r := AwgnFieldProjection.join_coordinates BB G w j
            change coordinates base C j=_ at l
            change coordinates head w j=_ at r
            rw [l]
            rw [r] at h
            have LC : (fun k=>C (Fin.castAdd d0 k))=B0 := funext (fun i=>Fin.addCases_left i)
            have RC : (fun k=>C (Fin.natAdd 3 k))=B1 := funext (fun i=>Fin.addCases_right i)
            rw [LC,RC]
            have ec : coordinates (Fin.cases PB.val G) B0 j=
                w (Fin.castAdd 2 (0:Fin (d0+1)))*PB.val j+coordinates G (fun k=>w (Fin.natAdd (d0+1) k)) j := by
              change finSum _=_
              rw [AwgnFieldProjection.finSum_succ]
              rfl
            have eb : coordinates BB (fun k=>w (Fin.castAdd 2 k)) j=
                w (Fin.castAdd 2 (0:Fin (d0+1)))*PB.val j+coordinates EF B1 j := by
              change finSum _=_
              rw [AwgnFieldProjection.finSum_succ]
              rfl
            rw [ec]
            rw [eb] at h
            let u0 := w (Fin.castAdd 2 (0:Fin (d0+1)))*PB.val j
            let u1 := coordinates EF B1 j
            let u2 := coordinates G (fun k=>w (Fin.natAdd (d0+1) k)) j
            change u0+u2+u1=0
            change u0+u1+u2=0 at h
            grind only
          have Czero := bI C C0
          refine Fin.addCases (motive:=fun u=>w u=0) ?_ ?_ u
          · intro j
            refine Fin.cases (motive:=fun j=>w (Fin.castAdd 2 j)=0) ?_ ?_ j
            · exact Czero (Fin.castAdd d0 (0:Fin 3))
            · intro k
              simpa only [C,B1,Fin.addCases_right] using Czero (Fin.natAdd 3 k)
          · intro k
            simpa only [C,B0,Fin.addCases_left,Fin.cases_succ] using Czero (Fin.castAdd d0 k.succ)
        have hy a u : dot (head a) (y u)=0 := by
          refine Fin.addCases (motive:=fun a=>dot (head a) (y u)=0) ?_ ?_ a
          · intro a
            simp only [head,BB,joinVectors,Fin.addCases_left]
            refine Fin.cases (motive:=fun a=>dot (Fin.cases PB.val EF a) (y u)=0) ?_ (fun b=>efy b u) a
            change dot PB.val (y u)=0
            have H := wo (XX 1) (FF u) two.2 (wf u)
            simpa only [XX,FF,AA,Fin.addCases_right,Fin.addCases_left,
              show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using H
          · intro k
            have H := wo (GG k) (FF u) (all k) (wf u)
            simpa only [head,joinVectors,G,GG,FF,Fin.addCases_right,Fin.addCases_left] using H
        have hw u a : dot (P.W0 u) (head a)=0 := by
          refine Fin.addCases (motive:=fun a=>dot (P.W0 u) (head a)=0) ?_ ?_ a 
          · intro a
            simp only [head,BB,joinVectors,Fin.addCases_left]
            exact Fin.cases (motive:=fun a=>dot (P.W0 u) (Fin.cases PB.val EF a)=0) (PB.orthW u) (efW u) a
          · intro j
            simp only [head,joinVectors,Fin.addCases_right,G]
            have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
            exact geo.2.1 _ (B.dm (k j)) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
              (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm (k j))) u
        let γ := fun k=>w (GG k)/α
        have gp k : 0<γ k := (dual_positive_quantities_nonzero _ _ (all k) two.1).2.2.2
        have rp' : 0<β/α := (dual_positive_quantities_nonzero _ _ two.2 two.1).2.2.2
        have eq : X.val=(fun j=> -((β/α)*PB.val j+coordinates G γ j)) := by
          funext j
          have e : γ=(fun k=>(1/α)*w (GG k)) := funext (fun k=>by dsimp [γ];grind only)
          rw [e,AwgnFieldProjection.coordinates_scale]
          have h := wm j
          change α*X.val j+β*PB.val j+coordinates G (fun k=>w (GG k)) j=0 at h
          have T := awgn_normalize_quad α β 1 0 (X.val j) (PB.val j) (coordinates G (fun k=>w (GG k)) j) 0 two.1 (by grind only)
          grind only
        have nz (x : Fin (n+7)→R) (m : coordSize x=1) : ∃ j,x j≠0 := by
          apply Classical.byContradiction
          intro no
          have e : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>no ⟨j,h⟩))
          rw [e] at m
          simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
          grind only
        have ax : coordSize X.val=1 := by have h:=X.mass;have z : X.weight=0 := wg 0 two.1;rw [z,AwgnFieldToolkit.zero_add] at h;exact h
        have bx : coordSize PB.val=1 := by have h:=PB.mass;have z : PB.weight=0 := wg 1 two.2;rw [z,AwgnFieldToolkit.zero_add] at h;exact h
        have rel := rels (XX 0) (XX 1) (fun e=>Nat.noConfusion (congrArg (fun v : Fin (2+(2+f))=>v.val) e))
        exact Or.inr (Or.inr (aligned_historical_heads_guard_family_full_terminal_seven_height_eight L R' time σ ss X PB
          H.mem J.mem H.inj J.inj (fun i j=>Ne.symm (dis j i)) D (fun u=>B.dm (k u)) (fun u=>B.dz (k u))
          (fun u=>H.ddis (k u) (fun a=>dk a u)) (fun u=>J.ddis (k u) (fun a=>lk a u)) (fun _ _ h=>ki (B.di h)) 0
          sp P.WL P.iw P.iv (β/α) γ rp' gp (wg 0 two.1) (wg 1 two.2) eq (nz _ ax) (nz _ bx) hInd hw (by omega)
          B.F B.fm H.fdis J.fdis (fun u j=>Ne.symm (B.df (k j) u)) y yl hy rel))
      have only : (0<α ∧ β=0) ∨ (α=0 ∧ 0<β) := by
        have ha := w0 (XX 0)
        have hb := w0 (XX 1)
        change 0≤α at ha
        change 0≤β at hb
        change 0<α ∨ 0<β at head
        grind only
      let D := fun u=>B.D (k u)
      have da u := H.ddis (k u) (fun a=>dk a u)
      have db u := J.ddis (k u) (fun a=>lk a u)
      have dy u j : dot (G u) (y j)=0 := by
        have hwo := wo (GG u) (FF j) (all u) (wf j)
        simpa only [AA,G,GG,FF,Fin.addCases_right,Fin.addCases_left] using hwo
      have dY (bz : β=0) u : dot (G u) PB.val=0 := by
        have hwo := wo (GG u) (XX 1) (all u) bz
        simpa only [AA,G,GG,XX,Fin.addCases_right,Fin.addCases_left,
          show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using hwo
      have dX (az : α=0) u : dot (G u) X.val=0 := by
        have hwo := wo (GG u) (XX 0) (all u) az
        simpa only [AA,G,GG,XX,Fin.addCases_right,Fin.addCases_left,Fin.cases_zero] using hwo
      have scale (x : Fin (n+7)→R) (a : R) (ap : 0<a)
          (rr : ∀ j,a*x j+coordinates G (fun u=>w (GG u)) j=0) :
          x=(fun j=> -(coordinates G (fun u=>w (GG u)/a) j)) := by
        funext j
        have en : (fun u=>w (GG u)/a)=(fun u=>(1/a)*w (GG u)) := funext (fun u=>by grind only)
        rw [en,AwgnFieldProjection.coordinates_scale]
        have h := congrArg (fun z:R=>z*(1/a)) (rr j)
        have g := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show a≠0 by grind only)
        grind only
      have sa u (ua : ∀ a,u≠A a) (ud : ∀ k,u≠D k) a : u≠Fin.addCases (motive:=fun _=>CentroidBlock m) A D a :=
        Fin.addCases (motive:=fun a=>u≠Fin.addCases (motive:=fun _=>CentroidBlock m) A D a)
          (fun j=>by simpa only [Fin.addCases_left] using ua j) (fun j=>by simpa only [Fin.addCases_right] using ud j) a
      have sb u (ub : ∀ a,u≠C a) (ud : ∀ k,u≠D k) a : u≠Fin.addCases (motive:=fun _=>CentroidBlock m) C D a :=
        Fin.addCases (motive:=fun a=>u≠Fin.addCases (motive:=fun _=>CentroidBlock m) C D a)
          (fun j=>by simpa only [Fin.addCases_left] using ub j) (fun j=>by simpa only [Fin.addCases_right] using ud j) a
      let RR := R'.withExactScheduleSix L.σ time
      rcases only with ⟨ap,bz⟩|⟨az,bp⟩
      · have rr u : α*X.val u+coordinates G (fun k=>w (GG k)) u=0 := by
          have h := wm u
          change α*X.val u+β*PB.val u+coordinates G (fun k=>w (GG k)) u=0 at h
          simpa only [bz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] using h
        rcases aligned_historical_absorb_guard_family_terminal_seven_height_eight L RR (fun _=>rfl) σ ss X PB
          (by omega) (by omega) H.mem J.mem H.inj J.inj dis D (fun k=>B.dm _) (fun k=>B.dz _) da db GI
          (fun _ _ h=>ki (B.di h)) B.F B.fm B.fi H.fdis J.fdis (fun u=>B.df (k u)) y yl (by omega) H.pInd J.pInd probeOr
          H.pW J.pW (fun a u=>H.pD (k u) (fun z=>dk z u) a (fun z=>dkOr z u))
          (fun a u=>J.pD (k u) (fun z=>lk z u) a (fun z=>lkOr z u))
          H.pY J.pY dy (fun a=>yd a) (dY bz) P.WL K0 sp P.iw P.iv _
          (fun k=>(dual_positive_quantities_nonzero _ _ (all k) ap).2.2.2) (wg 0 ap) (scale _ _ ap rr)
          (fun {_} ds {_} ap am {_} {_} tr=>cross_trace j l c cp jz relB
            (fun a=>sa _ (H.jdis a) (fun u=>Ne.symm (B.da (k u) j a)))
            (fun u=>sa _ (gl u) (fun a z=>lk u a (B.di z))) ds ap am tr) with two|one
        · exact Or.inr (Or.inl two)
        · exact Or.inr (Or.inr one)
      · have rr u : β*PB.val u+coordinates G (fun k=>w (GG k)) u=0 := by
          have h := wm u
          change α*X.val u+β*PB.val u+coordinates G (fun k=>w (GG k)) u=0 at h
          simpa only [az,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] using h
        rcases aligned_historical_absorb_guard_family_terminal_seven_height_eight RR L (fun _=>rfl) σ ss PB X
          (by omega) (by omega) J.mem H.mem J.inj H.inj (fun a b=>Ne.symm (dis b a)) D (fun k=>B.dm _) (fun k=>B.dz _) db da GI
          (fun _ _ h=>ki (B.di h)) B.F B.fm B.fi J.fdis H.fdis (fun u=>B.df (k u)) y yl (by omega) J.pInd H.pInd
          (fun a b=>(dot_comm _ _).trans (probeOr b a)) J.pW H.pW
          (fun a u=>J.pD (k u) (fun z=>lk z u) a (fun z=>lkOr z u))
          (fun a u=>H.pD (k u) (fun z=>dk z u) a (fun z=>dkOr z u))
          J.pY H.pY dy (fun a=>xd a) (dX az) P.WL K0 sp P.iw P.iv _
          (fun k=>(dual_positive_quantities_nonzero _ _ (all k) bp).2.2.2) (wg 1 bp) (scale _ _ bp rr)
          (fun {_} ds {_} ap am {_} {_} tr=>cross_trace i d r rp iz relA
            (fun a=>sb _ (J.jdis a) (fun u=>Ne.symm (B.da (k u) i a)))
            (fun u=>sb _ (gd u) (fun a z=>dk u a (B.di z))) ds ap am tr) with two|one
        · exact Or.inr (Or.inl two)
        · exact Or.inr (Or.inr one)
    apply Or.inr
    apply Or.inr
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
      obtain ⟨c',cp',cz',_⟩ := positive_circuit_reindex (fun i=>Vn (I i)) coeff cpos cz bas perm pi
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
