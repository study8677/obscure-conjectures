import AWGNHistoryAbsorbsGuardThenRetainedGuardLineComplete
import AWGNFourteenthMixedPairHistoricalCross
import AWGNHistoryAbsorbGuardFamilyZeroRetained
import AWGNTwoEntryTwoGuardPlaneTriangle
import AWGNTwoGuardPlaneIndexedPairKind
import AWGNAlignedTwoHistoriesGuardFamilyPlane
import AWGNAlignedTwoHistoriesOneCoverLine
import AWGNFourteenthBothGuardsSecondaryPlane
import AWGNFourteenthLowOneGuardInitialActivationSevenResidual
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNAlignHistoricalOffsetActivation
import AWGNAlignedTwoHistoryCoverFullSpanSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_mixed_then_pure_two_guards_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k l : Fin B.q) (ik : i≠k) (il : i≠l) (kl : k≠l) (d : Fin B.b)
    (G : Fin 2→Fin B.b) (Gi : Function.Injective G) (gd : ∀ a,G a≠d)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : B.k i+(B.k k+B.k l)=3)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0)
    (kz : (P.cov k).pk.weight=0) (lz : (P.cov l).pk.weight=0) (r : R) (rp : 0<r)
    (cd : ∀ a,(P.cov k).pk.val a+r*(P.cov l).pk.val a=0)
    (lg : ∀ a,dot (P.cov l).pk.val (v (B.D (G a)))=0)
    (dg : ∀ a,dot (v (B.D d)) (v (B.D (G a)))=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  obtain ⟨RH⟩ := B.pair_opposed_initial_blend k l kl P kz lz r rp cd K0 sp y yl
  classical
  let stage (z : Fin B.q) (zi : z≠i) := Classical.choice
    (B.low_one_guard_initial_activation i z (Ne.symm zi) d P iz u up ab K0 sp y yl)
  let L := H.stage
  let Q := RH.stageAfter sp 0
  have off t : Q.σ t=t+RH.J := rfl
  obtain ⟨La,Ra,time,Xa,xe,_⟩ := align_historical_offset_activation L Q RH.J off σ ss X
  let Ra' := Ra.withExactScheduleSix La.σ time
  obtain ⟨δ,ds,⟨Y⟩⟩ := Ra'.compactOn_some P.WL RH.mem RH.inj sp ω v P.iw P.iv
  let X' := Xa.along δ ds
  have xe' : X'.val=X.val := xe
  let A := B.activatesOneSites i d
  let M := B.opposedSites k l
  let E := B.activatesOneProbes i d
  let D := B.opposedProbes k l (P.cov l).pk.val
  have jM z (zk : z≠k) (zl : z≠l) a b : B.A z a≠M b :=
    Fin.addCases (motive:=fun b=>B.A z a≠M b)
      (fun b=>by simpa only [M,opposedSites,Fin.addCases_left] using B.dis z k zk a b)
      (fun b=>by simpa only [M,opposedSites,Fin.addCases_right] using B.dis z l zl a b) b
  have jA z (zi : z≠i) := (stage z zi).jdis
  have xD := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L σ ss X k l
    (jA k (Ne.symm ik)) (jA l (Ne.symm il)) kz lz r rp cd sp
  have dM b : B.D d≠M b := Fin.addCases (motive:=fun b=>B.D d≠M b)
    (fun b=>by simpa only [M,opposedSites,Fin.addCases_left] using B.da d k b)
    (fun b=>by simpa only [M,opposedSites,Fin.addCases_right] using B.da d l b) b
  let τ := fun t=>Ra'.σ (δ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences Ra'.σ δ Ra'.ss ds
  have cancel : (P.cov i).pk.val=(fun a=> -(u*v (B.D d) a)) :=
    funext (fun a=>awgn_add_eq_zero_negative _ _ (ab a))
  let S0 := (HistoricalGuardSponsor.ofCover (P.cov i).pk (B.am i) sp (v (B.D d)) u up iz cancel).along τ ts
  have dz := Y.noReturnFromSponsor sp (v (B.D d)) S0 (jM i ik il) (Y.polar _ (B.dm d) dM (B.dz d))
  have cI := Y.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) (jM i ik il) (B.l i) (B.lp i) (B.lz i)
  have yE a : dot (E a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (E a) Y.val=0)
    (fun a=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using cI a.succ)
    (fun _=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using dz) a
  have ED a b : dot (E a) (D b)=0 :=
    Fin.cases (motive:=fun b=>dot (E a) (D b)=0) ((stage l (Ne.symm il)).pJ a)
      (fun b=>Fin.addCases (motive:=fun b=>dot (E a) (D b.succ)=0)
        (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left]
          using (stage k (Ne.symm ik)).pTail a b.succ)
        (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right]
          using (stage l (Ne.symm il)).pTail a b.succ) b) b
  let J := joinVectors E D
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd RH.pInd ED
  have JW a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_right] using RH.pW a b) b
  have JY a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pY a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using RH.pY a b) a
  have JX a : dot (J a) X'.val=0 := Fin.addCases (motive:=fun a=>dot (J a) X'.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using X'.orthE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right,xe'] using xD a) a
  have JZ a : dot (J a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (J a) Y.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using yE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Y.orthE a) a
  have ma a b : M a≠A b := Fin.addCases (motive:=fun a=>M a≠A b)
    (fun a=>by simpa only [M,opposedSites,Fin.addCases_left] using jA k (Ne.symm ik) a b)
    (fun a=>by simpa only [M,opposedSites,Fin.addCases_right] using jA l (Ne.symm il) a b) a
  let WJ := joinVectors P.W0 J
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have WI := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 Ji JW
  have len : n+5=n+((B.k i+1)+(B.k k+B.k l+1)) := by omega
  let N := fun a : Fin (n+5)=>WJ (Fin.cast len a)
  have ni := independent_rows_cast len WJ WI
  have norm z (w : ∀ a,dot (P.W0 a) z=0) (j : ∀ a,dot (J a) z=0) a : dot (N a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (WJ a) z=0)
      (fun a=>by simpa only [WJ,joinVectors,Fin.addCases_left] using w a)
      (fun a=>by simpa only [WJ,joinVectors,Fin.addCases_right] using j a) (Fin.cast len a)
  let K' := fun a=>B.D (G a)
  have asep a b : K' a≠A b := Fin.addCases (motive:=fun b=>K' a≠A b)
    (fun b=>by simpa only [K',A,activatesOneSites,Fin.addCases_left] using B.da (G a) i b)
    (fun _=>by simpa only [K',A,activatesOneSites,Fin.addCases_right] using fun e=>gd a (B.di e)) b
  have msep a b : K' a≠M b := Fin.addCases (motive:=fun b=>K' a≠M b)
    (fun b=>by simpa only [K',M,opposedSites,Fin.addCases_left] using B.da (G a) k b)
    (fun b=>by simpa only [K',M,opposedSites,Fin.addCases_right] using B.da (G a) l b) b
  have ej a b : dot (E a) (v (K' b))=0 := Fin.addCases (motive:=fun a=>dot (E a) (v (K' b))=0)
    (fun a=>by simpa only [K',E,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ (G b))
    (fun _=>by simpa only [K',E,activatesOneProbes,joinVectors,Fin.addCases_right] using dg b) a
  have dj a b : dot (D a) (v (K' b))=0 := Fin.cases (motive:=fun a=>dot (D a) (v (K' b))=0) (lg b)
    (fun a=>Fin.addCases (motive:=fun a=>dot (D a.succ) (v (K' b))=0)
      (fun a=>by simpa only [K',D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed k a.succ (G b))
      (fun a=>by simpa only [K',D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed l a.succ (G b)) a) a
  have jg a b : dot (J a) (v (K' b))=0 := Fin.addCases (motive:=fun a=>dot (J a) (v (K' b))=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using ej a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using dj a b) a
  have wn U (m : U∈base) a : dot (P.W0 a) (v U)=0 :=
    geo.2.1 _ m _ _ (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ m) a
  have dn c : ∃ j,v (K' c) j≠0 := by
    have di : CoordinateIndependent (fun _ : Fin 1=>v (K' c)) := independent_injective_owner_subframe _ B.dd
      (fun _=>G c) (fun _ _ _=>Subsingleton.elim _ _)
    apply Classical.byContradiction
    intro no
    have e j : v (K' c) j=0 := Classical.byContradiction (fun h=>no ⟨j,h⟩)
    have a := di (fun _=>1) (fun j=>by
      change AwgnFieldProjection.finSum (fun _ : Fin 1=>(1:R)*v (K' c) j)=0
      simp only [e,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]) 0
    grind only
  rcases aligned_two_histories_guard_family_plane La Ra time δ ds X' Y H.mem RH.mem
    (fun a b=>Ne.symm (ma b a)) sp B.F B.fm B.fi H.fdis RH.fdis y yl K'
    (fun a=>B.dm (G a)) (fun _ _ eq=>Gi (B.di eq)) asep msep (fun a j=>B.df (G a) j) dn
    (fun a=>B.dz (G a) ▸ P.iw _ (B.dm (G a))) (fun a=>P.iv _ (B.dm (G a))) N ni
    (norm _ X'.orthW JX) (norm _ Y.orthW JZ) (fun a b=>norm _ (wn _ (B.dm (G b))) (jg · b) a)
    (fun i=>norm _ (fun a=>geo.2.2 _ (B.fm i) _ (yl i) a) (fun a=>JY a i)) with w|packet
  · exact Or.inl w
  · obtain ⟨a,I,c,lo,hi,Ii,iz0,cp,dep,ind,ort,full⟩ := packet
    let p : Fin 2→Fin (n+7)→R := Fin.cases X'.val (fun _=>Y.val)
    let w : Fin 2→R := Fin.cases X'.weight (fun _=>Y.weight)
    have gI : CoordinateIndependent (fun b=>v (K' b)) := independent_injective_owner_subframe _ B.dd G Gi
    have dI : Function.Injective K' := fun _ _ e=>Gi (B.di e)
    by_cases a1 : a=1
    · subst a
      have nv t : w t=0→∃ a,p t a≠0 := by
        have nz (x : Fin (n+7)→R) (v : R) (mass : v+coordSize x=1) (vz : v=0) : ∃ a,x a≠0 := by
          apply Classical.byContradiction
          intro no
          have eq : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>no ⟨j,e⟩))
          rw [vz,eq] at mass
          simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mass
          grind only
        exact Fin.cases (motive:=fun t=>w t=0→∃ a,p t a≠0)
          (nz _ _ X'.mass) (fun _=>nz _ _ Y.mass) t
      have np a b : dot (N a) (p b)=0 := Fin.cases (motive:=fun b=>dot (N a) (p b)=0)
        (norm _ X'.orthW JX a) (fun _=>norm _ Y.orthW JZ a) b
      obtain ⟨h,z,hz,w',wp,ab',ex,rg,fy⟩ := two_guard_plane_indexed_pair_kind N ni p
        (fun b=>v (K' b)) w y gI (fun a b=>norm _ (wn _ (B.dm (G b))) (jg · b) a) np nv I Ii c cp iz0 dep ort
      obtain ⟨z',zz⟩ := (by decide : ∀ z : Fin 2,∃ z',z'≠z) z
      let d' : Fin 1→CentroidBlock m := fun _=>K' z
      let g' := K' z'
      have gd' a : g'≠d' a := fun e=>zz (dI e)
      have dsI : CoordinateIndependent (fun a=>v (d' a)) :=
        independent_injective_owner_subframe _ gI (fun _=>z) (fun _ _ _=>Subsingleton.elim _ _)
      have gg a : dot (v (d' a)) (v g')=0 := rg z' zz
      have sep1 {a : Nat} {A' : Fin a→CentroidBlock m} U (old : ∀ a,U≠A' a) (dd : U≠K' z)
          b : U≠(Fin.addCases (motive:=fun _ : Fin (a+1)=>CentroidBlock m) A' d') b :=
        Fin.addCases (motive:=fun b=>U≠(Fin.addCases (motive:=fun _ : Fin (a+1)=>CentroidBlock m) A' d') b)
          (fun a=>by simpa only [Fin.addCases_left] using old a)
          (fun _=>by simpa only [Fin.addCases_right,d'] using dd) b
      have sep2 {a : Nat} {A' : Fin a→CentroidBlock m} U (old : ∀ a,U≠A' a) (gg : U≠g')
          b : U≠(appendReservedOwner A' g') b :=
        Fin.addCases (motive:=fun b=>U≠(appendReservedOwner A' g') b)
          (fun a=>by simpa only [append_reserved_owner_left] using old a)
          (fun _=>by simpa only [append_reserved_owner_right] using gg) b
      have cEq : p h=(fun j=> -(coordinates (fun a=>v (d' a)) (fun _=>w') j)) := by
        funext j
        simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
        exact awgn_add_eq_zero_negative _ _ (ab' j)
      apply Or.inr
      rcases (by decide : ∀ h : Fin 2,h=0∨h=1) h with rfl|rfl
      · exact history_absorbs_guard_then_retained_guard_line_complete La Ra time δ ds X' Y
          d' (fun _=>B.dm (G z)) (fun _=>B.dz (G z)) (fun _=>asep z) (fun _=>msep z)
          (fun _ _ _=>Subsingleton.elim _ _) dsI g' (B.dm (G z')) (B.dz (G z')) (dn z')
          (asep z') (msep z') gd' (ej · z') (dj · z') gg yE (fun _=>ex 1 (by decide))
          H.mem H.inj RH.mem RH.inj (fun a b=>Ne.symm (ma b a))
          B.F B.fm B.fi H.fdis RH.fdis (fun a _=>Ne.symm (B.df (G z) a)) (B.df (G z')) y yl K0 sp P.WL P.iw P.iv
          (fun _=>w') (fun _=>wp) hz cEq (by omega) H.pInd H.pW H.pY RH.pInd RH.pW RH.pY
          (fun a _=>ej a z) ED (fun _ b=>(dot_comm _ _).trans (dj b z)) (fun _=>fy)
          (fun U η es XX=>historical_compact_orthogonal_to_opposed_simplex_probes_seven B P U η es XX k l
            (fun a=>sep1 _ (jA k (Ne.symm ik) a) (Ne.symm (B.da (G z) k a)))
            (fun a=>sep1 _ (jA l (Ne.symm il) a) (Ne.symm (B.da (G z) l a))) kz lz r rp cd sp)
          (fun U η es XX=>historical_compact_orthogonal_to_opposed_simplex_probes_seven B P U η es XX k l
            (fun a=>sep2 _ (sep1 _ (jA k (Ne.symm ik) a) (Ne.symm (B.da (G z) k a))) (Ne.symm (B.da (G z') k a)))
            (fun a=>sep2 _ (sep1 _ (jA l (Ne.symm il) a) (Ne.symm (B.da (G z) l a))) (Ne.symm (B.da (G z') l a)))
            kz lz r rp cd sp)
          (fun U η es XX=>B.mixed_pair_historical_cross P i d iz u up ab U η es XX
            (fun a=>sep2 _ (jM i ik il a) (Ne.symm (B.da (G z') i a)))
            (sep2 _ dM (fun e=>gd z' (B.di e.symm))) sp)
      · have tc t : La.σ t=Ra'.σ t := rfl
        let X0 : HistoricalCompactOn (La.withExactScheduleSix Ra'.σ tc) P.W0 ω v δ := X'
        exact history_absorbs_guard_then_retained_guard_line_complete Ra' La tc δ ds Y X0
          d' (fun _=>B.dm (G z)) (fun _=>B.dz (G z)) (fun _=>msep z) (fun _=>asep z)
          (fun _ _ _=>Subsingleton.elim _ _) dsI g' (B.dm (G z')) (B.dz (G z')) (dn z')
          (msep z') (asep z') gd' (dj · z') (ej · z') gg
          (fun a=>by change dot (D a) X'.val=0; rw [xe']; exact xD a) (fun _=>ex 0 (by decide))
          RH.mem RH.inj H.mem H.inj ma
          B.F B.fm B.fi RH.fdis H.fdis (fun a _=>Ne.symm (B.df (G z) a)) (B.df (G z')) y yl K0 sp P.WL P.iw P.iv
          (fun _=>w') (fun _=>wp) hz cEq (by omega) RH.pInd RH.pW RH.pY H.pInd H.pW H.pY
          (fun a _=>dj a z) (fun a b=>(dot_comm _ _).trans (ED b a)) (fun _ b=>(dot_comm _ _).trans (ej b z)) (fun _=>fy)
          (fun U η es XX=>B.mixed_pair_historical_cross P i d iz u up ab U η es XX
            (fun a=>sep1 _ (jM i ik il a) (Ne.symm (B.da (G z) i a))) (sep1 _ dM (fun e=>gd z (B.di e.symm))) sp)
          (fun U η es XX=>B.mixed_pair_historical_cross P i d iz u up ab U η es XX
            (fun a=>sep2 _ (sep1 _ (jM i ik il a) (Ne.symm (B.da (G z) i a))) (Ne.symm (B.da (G z') i a)))
            (sep2 _ (sep1 _ dM (fun e=>gd z (B.di e.symm))) (fun e=>gd z' (B.di e.symm))) sp)
          (fun U η es XX=>historical_compact_orthogonal_to_opposed_simplex_probes_seven B P U η es XX k l
            (fun a=>sep2 _ (jA k (Ne.symm ik) a) (Ne.symm (B.da (G z') k a)))
            (fun a=>sep2 _ (jA l (Ne.symm il) a) (Ne.symm (B.da (G z') l a))) kz lz r rp cd sp)
    · have a2 : a=2 := by omega
      subst a
      obtain ⟨t,tz,ex,yz,u',up',eq⟩ := two_entry_two_guard_plane_triangle p (fun b=>v (K' b)) w y
        I Ii c cp iz0 dep ind ort (full rfl)
      apply Or.inr
      apply Or.inr
      rcases (by decide : ∀ t : Fin 2,t=0∨t=1) t with rfl|rfl
      · exact history_absorbs_guard_family_zero_retained_full_span La Ra time δ ds X' Y (ex 1 (by decide)).2
          K' (fun a=>B.dm (G a)) (fun a=>B.dz (G a)) asep msep dI gI
          H.mem H.inj RH.mem RH.inj (fun a b=>Ne.symm (ma b a))
          B.F B.fm B.fi H.fdis RH.fdis (fun a b=>Ne.symm (B.df (G b) a)) y yl K0 sp P.WL P.iw P.iv
          u' up' tz eq (by omega) H.pInd H.pW H.pY RH.pInd RH.pW RH.pY
          ej ED (fun a b=>(dot_comm _ _).trans (dj b a))
          (fun a b=>by rw [yz];exact AwgnFieldProjection.dot_zero_right _)
          (fun U η es Xnew=>by
            let M' : Fin ((B.k i+1+1)+2)→CentroidBlock m := Fin.addCases A K'
            have sep z (zA : ∀ a,z≠A a) (zG : ∀ a,z≠K' a) b : z≠M' b :=
              Fin.addCases (motive:=fun b=>z≠M' b)
                (fun b=>by simpa only [M',Fin.addCases_left] using zA b)
                (fun b=>by simpa only [M',Fin.addCases_right] using zG b) b
            exact historical_compact_orthogonal_to_opposed_simplex_probes_seven B P U η es Xnew k l
              (fun a=>sep _ (jA k (Ne.symm ik) a) (fun b=>Ne.symm (B.da (G b) k a)))
              (fun a=>sep _ (jA l (Ne.symm il) a) (fun b=>Ne.symm (B.da (G b) l a)))
              kz lz r rp cd sp)
      · have tc t : La.σ t=Ra'.σ t := rfl
        let X0 : HistoricalCompactOn (La.withExactScheduleSix Ra'.σ tc) P.W0 ω v δ := X'
        exact history_absorbs_guard_family_zero_retained_full_span Ra' La tc δ ds Y X0 (ex 0 (by decide)).2
          K' (fun a=>B.dm (G a)) (fun a=>B.dz (G a)) msep asep dI gI
          RH.mem RH.inj H.mem H.inj ma
          B.F B.fm B.fi RH.fdis H.fdis (fun a b=>Ne.symm (B.df (G b) a)) y yl K0 sp P.WL P.iw P.iv
          u' up' tz eq (by omega) RH.pInd RH.pW RH.pY H.pInd H.pW H.pY
          dj (fun a b=>(dot_comm _ _).trans (ED b a)) (fun a b=>(dot_comm _ _).trans (ej b a))
          (fun a b=>by rw [yz];exact AwgnFieldProjection.dot_zero_right _)
          (fun U η es Xnew=>by
            let M' : Fin (((B.k k+1)+(B.k l+1))+2)→CentroidBlock m := Fin.addCases M K'
            have sep z (zM : ∀ a,z≠M a) (zG : ∀ a,z≠K' a) b : z≠M' b :=
              Fin.addCases (motive:=fun b=>z≠M' b)
                (fun b=>by simpa only [M',Fin.addCases_left] using zM b)
                (fun b=>by simpa only [M',Fin.addCases_right] using zG b) b
            exact B.mixed_pair_historical_cross P i d iz u up ab U η es Xnew
              (fun a=>sep _ (jM i ik il a) (fun b=>Ne.symm (B.da (G b) i a)))
              (sep _ dM (fun b e=>gd b (B.di e.symm))) sp)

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
