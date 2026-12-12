import AWGNFourteenthThreeMixedHistoriesLine
import AWGNFourteenthHistoryAbsorbsCoverRetainedHistorySpareLineExact
import AWGNFourteenthTwoOpposedHistoriesCoverRawLineExact
import AWGNFourteenthHistoryAbsorbsRawRetainedCoverLineExact
import AWGNFourteenthHistoryCoverGuardTriangleZeroRetained
import AWGNAlignedHistoricalHeadsGuardFamilyCalibratedStageExactSeven
import AWGNIndependentPairSeparatedByFamily
import AWGNThreeEntryOneGuardPlaneTriangle
import AWGNThreeEntryOneGuardPlanePair
import AWGNAlignedTwoHistoriesCoverGuardFamilyPlane
import AWGNFourteenthMixedPairHistoricalCross
import AWGNFourteenthAlignedDisjointGuardActivationSevenResidual
import AWGNFourteenthLastDisjointTerminalSevenResidual
import AWGNHistoryCoverOppositionWithRetainedHistoryFullSpan
import AWGNAlignedTwoHistoryOppositionRetainedFullSpan
import AWGNThreePlaneOpposedPairOrientation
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
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_two_disjoint_mixed_pairs_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i k m₀ : Fin B.q) (ik : i≠k) (d g : Fin B.b) (dg : d≠g)
    (mi : m₀≠i) (mk : m₀≠k) (b : Fin B.b) (bd : b≠d) (bg : b≠g)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : (B.k i+B.k k)+B.k m₀=3)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0)
    (kz : (P.cov k).pk.weight=0) (r : R) (rp : 0<r)
    (cd : ∀ a,(P.cov k).pk.val a+r*v (B.D g) a=0)
    (db : dot (v (B.D d)) (v (B.D b))=0)
    (gb : dot (v (B.D g)) (v (B.D b))=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) := by
  classical
  obtain ⟨H⟩ := B.low_one_guard_initial_activation i k ik d P iz u up ab K0 sp y yl
  obtain ⟨RH,La,Ra,tEq,_,dis,ED⟩ := H.align_second_disjoint_guard g ik dg r rp kz cd K0 sp yl
  have time t : Ra.σ t=La.σ t := congrFun tEq.symm t
  let Ra' := Ra.withExactScheduleSix La.σ time
  obtain ⟨δ,ds,⟨X'⟩,⟨Y⟩⟩ := two_histories_compact_on_common_tail La Ra' P.WL
    H.mem H.inj RH.mem RH.inj sp ω v P.iw P.iv
  obtain ⟨Ip⟩ := B.low_one_guard_initial_activation i m₀ (Ne.symm mi) d P iz u up ab K0 sp y yl
  obtain ⟨Kp⟩ := B.low_one_guard_initial_activation k m₀ (Ne.symm mk) g P kz r rp cd K0 sp y yl
  let A := B.activatesOneSites i d
  let M := B.activatesOneSites k g
  let E := B.activatesOneProbes i d
  let D := B.activatesOneProbes k g
  have jM z (zk : z≠k) a b : B.A z a≠M b :=
    Fin.addCases (motive:=fun b=>B.A z a≠M b)
      (fun b=>by simpa only [M,activatesOneSites,Fin.addCases_left] using B.dis z k zk a b)
      (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using Ne.symm (B.da g z a)) b
  have jA z (zi : z≠i) a b : B.A z a≠A b :=
    Fin.addCases (motive:=fun b=>B.A z a≠A b)
      (fun b=>by simpa only [A,activatesOneSites,Fin.addCases_left] using B.dis z i zi a b)
      (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using Ne.symm (B.da d z a)) b
  have dM b : B.D d≠M b := Fin.addCases (motive:=fun b=>B.D d≠M b)
    (fun b=>by simpa only [M,activatesOneSites,Fin.addCases_left] using B.da d k b)
    (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using fun h=>dg (B.di h)) b
  have gA b : B.D g≠A b := Fin.addCases (motive:=fun b=>B.D g≠A b)
    (fun b=>by simpa only [A,activatesOneSites,Fin.addCases_left] using B.da g i b)
    (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using fun h=>dg (B.di h.symm)) b
  have xD := B.mixed_pair_historical_cross P k g kz r rp cd La δ ds X' (jA k (Ne.symm ik)) gA sp
  have yE := B.mixed_pair_historical_cross P i d iz u up ab Ra' δ ds Y (jM i ik) dM sp
  have tailGeom z := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k z)=>⟨z,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  let J := joinVectors E D
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd RH.pInd ED
  have JW a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_right] using (show dot (P.W0 a) (D b)=0 from RH.pW a b)) b
  have JY a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pY a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using RH.pY a b) a
  have JX a : dot (J a) X'.val=0 := Fin.addCases (motive:=fun a=>dot (J a) X'.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using X'.orthE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using xD a) a
  have JZ a : dot (J a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (J a) Y.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using yE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Y.orthE a) a
  have ma a b : M a≠A b := Ne.symm (dis b a)
  let T := fun a : Fin (B.k m₀)=>v (B.A m₀ a.succ)
  let V := joinVectors J T
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have TW a b : dot (P.W0 a) (T b)=0 :=
    geo.2.1 _ (B.am m₀ b.succ) _ _ (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am m₀ b.succ)) a
  have TY a b : dot (T a) (y b)=0 := by
    simpa only [T,Fin.addCases_right] using (tailGeom m₀).2.1 a (Fin.natAdd B.q b)
  have TC a b : dot (T a) (P.cov b).pk.val=0 := by
    simpa only [T,Fin.addCases_left] using (tailGeom m₀).2.1 a (Fin.castAdd f b)
  have JT a b : dot (J a) (T b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (T b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left,T] using Ip.pTail a b.succ)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right,T] using Kp.pTail a b.succ) a
  have VI : CoordinateIndependent V :=
    AwgnFieldProjection.independent_orthogonal_join _ _ Ji (B.tail_independent m₀) JT
  have VW a b : dot (P.W0 a) (V b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (V b)=0)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_left] using JW a b)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_right] using TW a b) b
  have ax b : dot (T b) X'.val=0 :=
    X'.orthogonalPositiveCore (B.A m₀) (B.am m₀) (B.az m₀) (jA m₀ mi)
      (B.l m₀) (B.lp m₀) (B.lz m₀) b.succ
  have az b : dot (T b) Y.val=0 :=
    Y.orthogonalPositiveCore (B.A m₀) (B.am m₀) (B.az m₀) (jM m₀ mk)
      (B.l m₀) (B.lp m₀) (B.lz m₀) b.succ
  have Jc a : dot (J a) (P.cov m₀).pk.val=0 := Fin.addCases (motive:=fun a=>dot (J a) (P.cov m₀).pk.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using Ip.pJ a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Kp.pJ a) a
  have ext (x : Fin (n+7)→R) (jx : ∀ a,dot (J a) x=0) (tx : ∀ a,dot (T a) x=0) a : dot (V a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (V a) x=0)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_left] using jx a)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_right] using tx a) a
  let M' := joinVectors P.W0 V
  have Mi' : CoordinateIndependent M' := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 VI VW
  have len : n+5 = n+(((B.k i+1)+(B.k k+1))+B.k m₀) := by omega
  let N := fun a : Fin (n+5)=>M' (Fin.cast len a)
  have ni : CoordinateIndependent N := independent_rows_cast len M' Mi'
  have nor x (w : ∀ a,dot (P.W0 a) x=0) (v : ∀ a,dot (V a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (M' a) x=0)
      (fun a=>by simpa only [M',joinVectors,Fin.addCases_left] using w a)
      (fun a=>by simpa only [M',joinVectors,Fin.addCases_right] using v a) (Fin.cast len a)
  -- The sum of successor arities is definitionally a successor in the last summand.
  let Kd := fun _ : Fin 1=>B.D b
  have asep u : B.D b≠A u := Fin.addCases (motive:=fun a=>B.D b≠A a)
    (fun a=>by simpa only [A,activatesOneSites,Fin.addCases_left] using B.da b i a)
    (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using fun e=>bd (B.di e)) u
  have msep u : B.D b≠M u := Fin.addCases (motive:=fun a=>B.D b≠M a)
    (fun a=>by simpa only [M,activatesOneSites,Fin.addCases_left] using B.da b k a)
    (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using fun e=>bg (B.di e)) u
  have Eb a : dot (E a) (v (B.D b))=0 := Fin.addCases (motive:=fun a=>dot (E a) (v (B.D b))=0)
    (fun a=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ b)
    (fun _=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using db) a
  have Db a : dot (D a) (v (B.D b))=0 := Fin.addCases (motive:=fun a=>dot (D a) (v (B.D b))=0)
    (fun a=>by simpa only [D,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed k a.succ b)
    (fun _=>by simpa only [D,activatesOneProbes,joinVectors,Fin.addCases_right] using gb) a
  have Jb a : dot (J a) (v (B.D b))=0 := Fin.addCases (motive:=fun a=>dot (J a) (v (B.D b))=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using Eb a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Db a) a
  have bw a : dot (P.W0 a) (v (B.D b))=0 := geo.2.1 _ (B.dm b) _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm b)) a
  have bn : ∃ j,v (B.D b) j≠0 := by
    have S : CoordinateIndependent (fun _ : Fin 1=>v (B.D b)) := independent_injective_owner_subframe _ B.dd
      (fun _=>b) (fun _ _ _=>Subsingleton.elim _ _)
    apply Classical.byContradiction
    intro no
    have e j : v (B.D b) j=0 := Classical.byContradiction (fun h=>no ⟨j,h⟩)
    have a := S (fun _=>1) (fun j=>by
      change AwgnFieldProjection.finSum (fun _ : Fin 1=>(1:R)*v (B.D b) j)=0
      simp only [e,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]) 0
    grind only
  rcases aligned_two_histories_cover_guard_family_plane La Ra time δ ds X' Y (P.cov m₀).pk
    H.mem RH.mem (B.am m₀) (fun a b=>Ne.symm (ma b a))
    (fun a b=>Ne.symm (jA m₀ mi b a)) (fun a b=>Ne.symm (jM m₀ mk b a))
    sp B.F B.fm B.fi H.fdis RH.fdis (fun a=>B.fa a m₀) y yl Kd (fun _=>B.dm b)
    (fun _ _ _=>Subsingleton.elim _ _) (fun _=>asep) (fun _=>msep) (fun _=>B.da b m₀) (fun _=>B.df b)
    (fun _=>bn) (fun _=>B.dz b ▸ P.iw _ (B.dm b)) (fun _=>P.iv _ (B.dm b)) N ni
    (nor _ X'.orthW (ext _ JX ax)) (nor _ Y.orthW (ext _ JZ az))
    (nor _ (P.cov m₀).pk.Wval (ext _ Jc (TC · m₀))) (fun a _=>nor _ bw (ext _ Jb (fun a=>B.ed _ a.succ b)) a)
    (fun a=>nor _ (fun b=>geo.2.2 _ (B.fm a) _ (yl a) b) (ext _ (JY · a) (TY · a))) with win|circ
  · exact Or.inl (by simpa only [show 1+(1+f)=2+f by omega] using win)
  · obtain ⟨a,I,c,lo,hi,Ii,wz,cp,dep,ind,ex,full⟩ := circ
    let p : Fin 3→Fin (n+7)→R := Fin.cases X'.val (Fin.cases Y.val (fun _=>(P.cov m₀).pk.val))
    let w : Fin 3→R := Fin.cases X'.weight (Fin.cases Y.weight (fun _=>(P.cov m₀).pk.weight))
    by_cases ha : a=1
    · subst a
      obtain ⟨j,u',ord,az',uz,r',rp',eq,ex,fy⟩ :=
        three_entry_one_guard_plane_pair p (fun _ : Fin 1=>v (B.D b)) w y I Ii c cp wz dep ind ex
      by_cases e : u'=3
      · subst u'
        rcases (by decide : ∀ j : Fin 3,j=0∨j=1∨j=2) j with rfl|rfl|rfl
        · rcases B.history_absorbs_raw_retained_cover_line_exact m₀ b P K0 sp y yl (by omega)
            La Ra time δ ds X' Y H.mem H.inj RH.mem RH.inj ma
            H.fdis RH.fdis (jA m₀ mi) (jM m₀ mk) asep msep H.pInd H.pW H.pY
            RH.pInd RH.pW RH.pY ED
            (fun a=>(dot_comm _ _).trans (Db a)) Ip.pJ Kp.pJ (fun a b=>Ip.pTail a b.succ)
            (fun a b=>Kp.pTail a b.succ) Eb (ex 2 (by decide) (by decide)).2 (fun a=>(fy a).2)
            yE (ex 1 (by decide) (by decide)).2 az' r' rp' eq (by
              intro Stage η es XX a
              let N := Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B.D b)
              have sep U (uA : ∀ a,U≠A a) (ub : U≠B.D b) a : U≠N a :=
                Fin.addCases (motive:=fun a=>U≠N a)
                  (fun a=>by simpa only [N,Fin.addCases_left] using uA a)
                  (fun _=>by simpa only [N,Fin.addCases_right] using ub) a
              exact B.mixed_pair_historical_cross P k g kz r rp cd Stage η es XX
                (fun a=>sep _ (jA k (Ne.symm ik) a) (Ne.symm (B.da b k a)))
                (sep _ gA (fun e=>bg (B.di e.symm))) sp a) (by
              intro Stage η es XX a
              let N := Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B.D b)
              let N' := entryJoin3 N (B.A m₀) (fun a : Fin 0=>Fin.elim0 a)
              have sep U (uA : ∀ a,U≠A a) (ub : U≠B.D b) (uc : ∀ a,U≠B.A m₀ a) a : U≠N' a :=
                Fin.addCases (motive:=fun a=>U≠N' a)
                  (fun a=>Fin.addCases (motive:=fun a=>U≠N' (Fin.castAdd 0 a))
                    (fun a=>by
                      simp only [N',entryJoin3_left]
                      exact Fin.addCases (motive:=fun t=>U≠N t)
                        (fun t=>by simpa only [N,Fin.addCases_left] using uA t)
                        (fun _=>by simpa only [N,Fin.addCases_right] using ub) a)
                    (fun a=>by simpa only [N',entryJoin3_middle] using uc a) a)
                  (fun a=>Fin.elim0 a) a
              exact B.mixed_pair_historical_cross P k g kz r rp cd Stage η es XX
                (fun a=>sep _ (jA k (Ne.symm ik) a) (Ne.symm (B.da b k a)) (B.dis k m₀ (Ne.symm mk) a))
                (sep _ gA (fun e=>bg (B.di e.symm)) (B.da g m₀)) sp a) (by
              intro Stage η es XX a
              let N := entryJoin3 M (B.A m₀) (fun a : Fin 0=>Fin.elim0 a)
              have sep U (uA : ∀ a,U≠M a) (uc : ∀ a,U≠B.A m₀ a) a : U≠N a :=
                Fin.addCases (motive:=fun a=>U≠N a)
                  (fun a=>Fin.addCases (motive:=fun a=>U≠N (Fin.castAdd 0 a))
                    (fun a=>by simpa only [N,entryJoin3_left] using uA a)
                    (fun a=>by simpa only [N,entryJoin3_middle] using uc a) a)
                  (fun a=>Fin.elim0 a) a
              exact B.mixed_pair_historical_cross P i d iz u up ab Stage η es XX
                (fun a=>sep _ (jM i (ik) a) (B.dis i m₀ (Ne.symm mi) a))
                (sep _ dM (B.da d m₀)) sp a) with w|w|w
          · exact Or.inr (Or.inr (Or.inr (by simpa only [Nat.add_comm f 2] using w)))
          · exact Or.inr (Or.inl w)
          · exact Or.inr (Or.inr (Or.inl w))
        · have tc t : La.σ t=Ra'.σ t := rfl
          let X0 : HistoricalCompactOn (La.withExactScheduleSix Ra'.σ tc) P.W0 ω v δ := X'
          rcases B.history_absorbs_raw_retained_cover_line_exact m₀ b P K0 sp y yl (by omega)
            Ra' La tc δ ds Y X0 RH.mem RH.inj H.mem H.inj (fun a b=>Ne.symm (ma b a))
            RH.fdis H.fdis (jM m₀ mk) (jA m₀ mi) msep asep RH.pInd RH.pW RH.pY
            H.pInd H.pW H.pY (fun a b=>(dot_comm _ _).trans (ED b a))
            (fun a=>(dot_comm _ _).trans (Eb a)) Kp.pJ Ip.pJ (fun a b=>Kp.pTail a b.succ)
            (fun a b=>Ip.pTail a b.succ) Db (ex 2 (by decide) (by decide)).2 (fun a=>(fy a).2)
            xD (ex 0 (by decide) (by decide)).2 az' r' rp' eq (by
              intro Stage η es XX a
              let N := Fin.addCases (motive:=fun _=>CentroidBlock m) M (fun _ : Fin 1=>B.D b)
              have sep U (uA : ∀ a,U≠M a) (ub : U≠B.D b) a : U≠N a :=
                Fin.addCases (motive:=fun a=>U≠N a)
                  (fun a=>by simpa only [N,Fin.addCases_left] using uA a)
                  (fun _=>by simpa only [N,Fin.addCases_right] using ub) a
              exact B.mixed_pair_historical_cross P i d iz u up ab Stage η es XX
                (fun a=>sep _ (jM i (ik) a) (Ne.symm (B.da b i a)))
                (sep _ dM (fun e=>bd (B.di e.symm))) sp a) (by
              intro Stage η es XX a
              let N := Fin.addCases (motive:=fun _=>CentroidBlock m) M (fun _ : Fin 1=>B.D b)
              let N' := entryJoin3 N (B.A m₀) (fun a : Fin 0=>Fin.elim0 a)
              have sep U (uA : ∀ a,U≠M a) (ub : U≠B.D b) (uc : ∀ a,U≠B.A m₀ a) a : U≠N' a :=
                Fin.addCases (motive:=fun a=>U≠N' a)
                  (fun a=>Fin.addCases (motive:=fun a=>U≠N' (Fin.castAdd 0 a))
                    (fun a=>by
                      simp only [N',entryJoin3_left]
                      exact Fin.addCases (motive:=fun t=>U≠N t)
                        (fun t=>by simpa only [N,Fin.addCases_left] using uA t)
                        (fun _=>by simpa only [N,Fin.addCases_right] using ub) a)
                    (fun a=>by simpa only [N',entryJoin3_middle] using uc a) a)
                  (fun a=>Fin.elim0 a) a
              exact B.mixed_pair_historical_cross P i d iz u up ab Stage η es XX
                (fun a=>sep _ (jM i (ik) a) (Ne.symm (B.da b i a)) (B.dis i m₀ (Ne.symm mi) a))
                (sep _ dM (fun e=>bd (B.di e.symm)) (B.da d m₀)) sp a) (by
              intro Stage η es XX a
              let N := entryJoin3 A (B.A m₀) (fun a : Fin 0=>Fin.elim0 a)
              have sep U (uA : ∀ a,U≠A a) (uc : ∀ a,U≠B.A m₀ a) a : U≠N a :=
                Fin.addCases (motive:=fun a=>U≠N a)
                  (fun a=>Fin.addCases (motive:=fun a=>U≠N (Fin.castAdd 0 a))
                    (fun a=>by simpa only [N,entryJoin3_left] using uA a)
                    (fun a=>by simpa only [N,entryJoin3_middle] using uc a) a)
                  (fun a=>Fin.elim0 a) a
              exact B.mixed_pair_historical_cross P k g kz r rp cd Stage η es XX
                (fun a=>sep _ (jA k (Ne.symm ik) a) (B.dis k m₀ (Ne.symm mk) a))
                (sep _ gA (B.da g m₀)) sp a) with w|w|w
          · exact Or.inr (Or.inr (Or.inr (by simpa only [Nat.add_comm f 2] using w)))
          · exact Or.inr (Or.inl w)
          · exact Or.inr (Or.inr (Or.inl w))
        · obtain ⟨Z0,L0,R0,tL,tR,η,es,O,XX,YY,_,_,_,_⟩ :=
            B.align_third_mixed_on_exact_clock m₀ i mi b P y yl K0 sp az' r' rp' eq La Ra time δ ds X' Y
          let L1 := L0.withExactScheduleSix Z0.σ tL
          let R1 := R0.withExactScheduleSix Z0.σ tR
          let I : Fin 3→Fin B.q := Fin.cases i (Fin.cases k (fun _ : Fin 1=>m₀))
          let G : Fin 3→Fin B.b := Fin.cases d (Fin.cases g (fun _ : Fin 1=>b))
          have cs (j : Fin 3) := (by decide : ∀ j : Fin 3,j=0∨j=1∨j=2) j
          have Ii : Function.Injective I := by
            intro a b e
            rcases cs a with rfl|rfl|rfl <;> rcases cs b with rfl|rfl|rfl <;>
              first | rfl | exact (ik e).elim | exact (ik e.symm).elim | exact (mi e).elim | exact (mi e.symm).elim | exact (mk e).elim | exact (mk e.symm).elim
          have Gi : Function.Injective G := by
            intro a c e
            rcases cs a with rfl|rfl|rfl <;> rcases cs c with rfl|rfl|rfl <;>
              first | rfl | exact (dg e).elim | exact (dg e.symm).elim | exact (bd e).elim | exact (bd e.symm).elim | exact (bg e).elim | exact (bg e.symm).elim
          have zg a : (P.cov (I a)).pk.weight=0 := by
            rcases cs a with rfl|rfl|rfl
            · exact iz
            · exact kz
            · exact az'
          let rs : Fin 3→R := Fin.cases u (Fin.cases r (fun _ : Fin 1=>r'))
          have rpos a : 0<rs a := by
            rcases cs a with rfl|rfl|rfl
            · exact up
            · exact rp
            · exact rp'
          have rel a q : (P.cov (I a)).pk.val q+rs a*v (B.D (G a)) q=0 := by
            rcases cs a with rfl|rfl|rfl
            · exact ab q
            · exact cd q
            · exact eq q
          have dgg : dot (v (B.D d)) (v (B.D g))=0 := by
            simpa only [E,D,activatesOneProbes,joinVectors,Fin.addCases_right] using
              ED (Fin.natAdd (B.k i) (0 : Fin 1)) (Fin.natAdd (B.k k) (0 : Fin 1))
          have gg a c (ne : a≠c) : dot (v (B.D (G a))) (v (B.D (G c)))=0 := by
            rcases cs a with rfl|rfl|rfl <;> rcases cs c with rfl|rfl|rfl <;>
              first | exact (ne rfl).elim | exact dgg | exact db | exact gb | exact (dot_comm _ _).trans dgg | exact (dot_comm _ _).trans db | exact (dot_comm _ _).trans gb
          let T (a : Fin 3) := ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
            (B.activatesOneSites (I a) (G a)) (B.activatesOneProbes (I a) (G a))
          let Ls : ∀ a,T a := Fin.cases (motive:=T) L1 (Fin.cases (motive:=fun a=>T a.succ) R1 (fun _=>Z0))
          let Xs : ∀ a,HistoricalCompactOn (Ls a) P.W0 ω v η :=
            Fin.cases (motive:=fun a=>HistoricalCompactOn (Ls a) P.W0 ω v η) XX
              (Fin.cases (motive:=fun a=>HistoricalCompactOn (Ls a.succ) P.W0 ω v η) YY (fun _=>O))
          have clock a t : (Ls a).σ t=Z0.σ t := by
            rcases cs a with rfl|rfl|rfl <;> rfl
          rcases B.three_mixed_histories_line I Ii G Gi P y yl K0 sp zg rs rpos rel gg rank Ls
            (fun a c t=>(clock a t).trans (clock c t).symm) η es Xs with w|w
          · exact Or.inr (Or.inr (Or.inr (by simpa only [Nat.add_comm f 2] using w)))
          · exact Or.inr (Or.inr (Or.inl w))
      · have opts : u'=1∨u'=2 := by omega
        rcases opts with e'|e'
        · subst u'
          change j.val<1 at ord
          have j0 : j=0 := by omega
          subst j
          have sep U (uc : ∀ a,U≠B.A m₀ a) (ub : U≠B.D b) a : U≠B.activatesOneSites m₀ b a :=
            Fin.addCases (motive:=fun a=>U≠B.activatesOneSites m₀ b a)
              (fun a=>by simpa only [activatesOneSites,Fin.addCases_left] using uc a)
              (fun _=>by simpa only [activatesOneSites,Fin.addCases_right] using ub) a
          have fullTail a q : dot (J a) (v (B.A m₀ q))=0 :=
            Fin.addCases (motive:=fun a=>dot (J a) (v (B.A m₀ q))=0)
              (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using Ip.pTail a q)
              (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Kp.pTail a q) a
          rcases B.two_opposed_histories_cover_raw_line_exact m₀ i mi b P K0 sp y yl (by omega)
            La Ra time δ ds X' Y 0 H.mem H.inj RH.mem RH.inj dis H.fdis RH.fdis
            (jA m₀ mi) (jM m₀ mk) asep msep az' uz r' rp' eq Ji JW JY fullTail Jc Jb JZ
            (fun a=>(fy a).2) (fun a=>(dot_comm _ _).trans
              (Y.orthogonalPositiveCore (B.A m₀) (B.am m₀) (B.az m₀) (jM m₀ mk)
                (B.l m₀) (B.lp m₀) (B.lz m₀) a))
            (ex 2 (by decide) (by decide)).2 (ex 3 (by decide) (by decide)).2 (by
              intro Stage η es O a
              have left := B.mixed_pair_historical_cross P i d iz u up ab Stage η es O
                (fun a=>sep _ (B.dis i m₀ (Ne.symm mi) a) (Ne.symm (B.da b i a)))
                (sep _ (B.da d m₀) (fun e=>bd (B.di e.symm))) sp
              have right := B.mixed_pair_historical_cross P k g kz r rp cd Stage η es O
                (fun a=>sep _ (B.dis k m₀ (Ne.symm mk) a) (Ne.symm (B.da b k a)))
                (sep _ (B.da g m₀) (fun e=>bg (B.di e.symm))) sp
              exact Fin.addCases (motive:=fun a=>dot (J a) O.val=0)
                (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using left a)
                (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using right a) a) with w|w|w
          · exact Or.inr (Or.inr (Or.inr w))
          · exact Or.inr (Or.inl w)
          · exact Or.inr (Or.inr (Or.inl w))
        · subst u'
          change j.val<2 at ord
          have js : j=0∨j=1 := by omega
          rcases js with h0|h1
          · subst j
            rcases B.history_absorbs_cover_retained_history_spare_line_exact m₀ b P K0 sp y yl (by omega)
              La Ra time δ ds X' Y H.mem H.inj RH.mem RH.inj ma H.fdis RH.fdis (jA m₀ mi) (jM m₀ mk)
              asep msep H.pInd H.pW H.pY RH.pInd RH.pW RH.pY ED (fun a b=>Ip.pTail a b.succ)
              (fun a b=>Kp.pTail a b.succ) Ip.pJ Kp.pJ Eb Db yE az' uz r' rp' eq
              (ex 3 (by decide) (by decide)).2 (fun a=>(fy a).2) (ex 1 (by decide) (by decide)).2 (by
                intro N C Q apart Stage η es O a
                exact B.mixed_pair_historical_cross P k g kz r rp cd Stage η es O
                  (fun a=>apart _ (jA k (Ne.symm ik) a) (B.dis k m₀ (Ne.symm mk) a))
                  (apart _ gA (B.da g m₀)) sp a) (by
                intro Stage η es O a
                have sep U (um : ∀ a,U≠M a) (ub : U≠B.D b) j : U≠appendReservedOwner M (B.D b) j :=
                  Fin.addCases (motive:=fun j=>U≠appendReservedOwner M (B.D b) j)
                    (fun j=>by simpa only [appendReservedOwner,Fin.addCases_left] using um j)
                    (fun _=>by simpa only [appendReservedOwner,Fin.addCases_right] using ub) j
                exact B.mixed_pair_historical_cross P i d iz u up ab Stage η es O
                  (fun a=>sep _ (jM i ik a) (Ne.symm (B.da b i a)))
                  (sep _ dM (fun e=>bd (B.di e.symm))) sp a) (by
                intro N C Q apart Stage η es O a
                exact B.mixed_pair_historical_cross P k g kz r rp cd Stage η es O
                  (fun a=>apart _ (jA k (Ne.symm ik) a) (B.dis k m₀ (Ne.symm mk) a) (Ne.symm (B.da b k a)))
                  (apart _ gA (B.da g m₀) (fun e=>bg (B.di e.symm))) sp a) with w|w
            · exact Or.inr (Or.inr (Or.inr w))
            · exact Or.inr (Or.inr (Or.inl w))
          · subst j
            have tc t : La.σ t=Ra'.σ t := rfl
            let X0 : HistoricalCompactOn (La.withExactScheduleSix Ra'.σ tc) P.W0 ω v δ := X'
            rcases B.history_absorbs_cover_retained_history_spare_line_exact m₀ b P K0 sp y yl (by omega)
              Ra' La tc δ ds Y X0 RH.mem RH.inj H.mem H.inj (fun a b=>Ne.symm (ma b a)) RH.fdis H.fdis
              (jM m₀ mk) (jA m₀ mi) msep asep RH.pInd RH.pW RH.pY H.pInd H.pW H.pY
              (fun a b=>(dot_comm _ _).trans (ED b a)) (fun a b=>Kp.pTail a b.succ) (fun a b=>Ip.pTail a b.succ)
              Kp.pJ Ip.pJ Db Eb xD az' uz r' rp' eq (ex 3 (by decide) (by decide)).2
              (fun a=>(fy a).2) (ex 0 (by decide) (by decide)).2 (by
                intro N C Q apart Stage η es O a
                exact B.mixed_pair_historical_cross P i d iz u up ab Stage η es O
                  (fun a=>apart _ (jM i ik a) (B.dis i m₀ (Ne.symm mi) a))
                  (apart _ dM (B.da d m₀)) sp a) (by
                intro Stage η es O a
                have sep U (um : ∀ a,U≠A a) (ub : U≠B.D b) j : U≠appendReservedOwner A (B.D b) j :=
                  Fin.addCases (motive:=fun j=>U≠appendReservedOwner A (B.D b) j)
                    (fun j=>by simpa only [appendReservedOwner,Fin.addCases_left] using um j)
                    (fun _=>by simpa only [appendReservedOwner,Fin.addCases_right] using ub) j
                exact B.mixed_pair_historical_cross P k g kz r rp cd Stage η es O
                  (fun a=>sep _ (jA k (Ne.symm ik) a) (Ne.symm (B.da b k a)))
                  (sep _ gA (fun e=>bg (B.di e.symm))) sp a) (by
                intro N C Q apart Stage η es O a
                exact B.mixed_pair_historical_cross P i d iz u up ab Stage η es O
                  (fun a=>apart _ (jM i ik a) (B.dis i m₀ (Ne.symm mi) a) (Ne.symm (B.da b i a)))
                  (apart _ dM (B.da d m₀) (fun e=>bd (B.di e.symm))) sp a) with w|w
            · exact Or.inr (Or.inr (Or.inr w))
            · exact Or.inr (Or.inr (Or.inl w))
    · have ha' : a=2 := by omega
      subst a
      obtain ⟨a,j,c',aj,ca,cj,az',jz',_,e0,yz,r',u',rp',up',eq,bi⟩ :=
        three_entry_one_guard_plane_triangle p (v (B.D b)) w y I Ii c cp wz dep ind ex (full rfl)
      have pairs : ∀ a j c' : Fin 3,a.val<j.val→c'≠a→c'≠j→
          (a=0∧j=1∧c'=2)∨(a=0∧j=2∧c'=1)∨(a=1∧j=2∧c'=0) := by decide
      have zero (x : Fin (n+7)→R) a : dot x (y a)=0 := by rw [yz];exact AwgnFieldProjection.dot_zero_right _
      have dC a u : dot (v (B.A m₀ a)) (D u)=0 := (dot_comm _ _).trans (Kp.pTail u a)
      have eC a u : dot (v (B.A m₀ a)) (E u)=0 := (dot_comm _ _).trans (Ip.pTail u a)
      have dB a : dot (v (B.D b)) (D a)=0 := (dot_comm _ _).trans (Db a)
      have eB a : dot (v (B.D b)) (E a)=0 := (dot_comm _ _).trans (Eb a)
      rcases pairs a j c' aj ca cj with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · apply Or.inr;apply Or.inl
        let τ := fun t=>La.σ (δ t)
        have ts := strict_steps_compose_sequences La.σ δ La.ss ds
        let U := fun t=>coordinates (fun a=>Z (τ t) (A a)) (La.θ (δ t))
        let V' := fun t=>coordinates (fun a=>Z (τ t) (M a)) (Ra'.θ (δ t))
        let xr := fun t=>orthogonalResidual (fun i=>P.W (τ t) (X'.block.p i)) (X'.block.hp t) (U t)
        let yr := fun t=>orthogonalResidual (fun i=>P.W (τ t) (Y.block.p i)) (Y.block.hp t) (V' t)
        have rel : RelativeScoreTail (fun t=>dot (U t) (V' t)) (fun t=>dot (xr t) (yr t)) K := by
          exact two_prepared_blocks_relative_score (fun t=>P.W (τ t)) (fun t=>Z (τ t)) P.o
            (fun D=>D∈base) (fun t=>s (τ t)) (fun t=>sp (τ t)) K P.S A M RH.mem ma
            (fun t=>La.θ (δ t)) (fun t=>Ra'.θ (δ t)) (fun t a=>AwgnFieldToolkit.le_of_lt (Ra'.tp _ a))
            (fun t=>Ra'.tm (δ t)) X'.block Y.block
        have normY a : dot Y.val (J a)=0 := (dot_comm _ _).trans (JZ a)
        have normG a : dot (v (B.D b)) (J a)=0 := (dot_comm _ _).trans (Jb a)
        have ni' := independent_pair_separated_by_family Y.val (v (B.D b)) J bi Ji normY normG
        let R' := joinVectors (Fin.cases Y.val J) (fun _ : Fin 1=>v (B.D b))
        have mix x (h : dot Y.val x=0) (p : ∀ a,dot (J a) x=0) (g : dot (v (B.D b)) x=0) a :
            dot (R' a) x=0 :=
          Fin.addCases (motive:=fun a=>dot (R' a) x=0)
            (fun a=>Fin.cases (motive:=fun a=>dot (R' (Fin.castAdd 1 a)) x=0)
              (by simpa only [R',joinVectors,Fin.addCases_left,Fin.cases_zero] using h)
              (fun a=>by simpa only [R',joinVectors,Fin.addCases_left,Fin.cases_succ] using p a) a)
            (fun _=>by simpa only [R',joinVectors,Fin.addCases_right] using g) a
        have nw a b' : dot (P.W0 a) (R' b')=0 := (dot_comm _ _).trans
          (mix _ ((dot_comm _ _).trans (Y.orthW a)) (fun j=>(dot_comm _ _).trans (JW a j))
            ((dot_comm _ _).trans (bw a)) b')
        have anti : X'.val=(fun a=> -(r'*Y.val a+coordinates (fun _ : Fin 1=>v (B.D b)) (fun _=>u') a)) := by
          funext a
          have h := eq a
          change X'.val a+r'*Y.val a+u'*v (B.D b) a=0 at h
          simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
          grind only
        have xnz (x : Fin (n+7)→R) (w : R) (m : w+coordSize x=1) (wz : w=0) : ∃ j,x j≠0 := by
          apply Classical.byContradiction
          intro no
          have e : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>no ⟨j,h⟩))
          rw [wz,e] at m
          simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
          grind only
        obtain ⟨_,U',_⟩ := aligned_historical_heads_guard_family_calibrated_stage_exact_seven
          La Ra time δ ds X' Y 0 H.mem RH.mem H.inj RH.inj (fun a b=>dis a b)
          Kd (fun _=>B.dm b) (fun _=>B.dz b) (fun _=>asep) (fun _=>msep) (fun _ _ _=>Subsingleton.elim _ _)
          sp P.WL P.iw P.iv r' (fun _=>u') rp' (fun _=>up') az' jz' anti (xnz _ _ X'.mass az')
          (xnz _ _ Y.mass jz') ni' nw rel
        let M2 := entryJoin3 A M Kd
        have sep Z' (a : ∀ t,Z'≠A t) (m : ∀ t,Z'≠M t) (b' : Z'≠B.D b) t : Z'≠M2 t :=
          Fin.addCases (motive:=fun t=>Z'≠M2 t)
            (fun t=>Fin.addCases (motive:=fun t=>Z'≠M2 (Fin.castAdd 1 t))
              (fun t=>by simpa only [M2,entryJoin3_left] using a t)
              (fun t=>by simpa only [M2,entryJoin3_middle] using m t) t)
            (fun _=>by simpa only [M2,Kd,entryJoin3_right] using b') t
        have mm a : M2 a∈base := Fin.addCases (motive:=fun a=>M2 a∈base)
          (fun a=>Fin.addCases (motive:=fun a=>M2 (Fin.castAdd 1 a)∈base)
            (fun a=>by simpa only [M2,entryJoin3_left] using H.mem a)
            (fun a=>by simpa only [M2,entryJoin3_middle] using RH.mem a) a)
          (fun _=>by simpa only [M2,Kd,entryJoin3_right] using B.dm b) a
        have mi' : Function.Injective M2 := fin_join_injective_disjoint _ _
          (fin_join_injective_disjoint _ _ H.inj RH.inj dis) (fun _ _ _=>Subsingleton.elim _ _)
          (fun a _=>Fin.addCases (motive:=fun a=>Fin.addCases A M a≠B.D b)
            (fun a=>by simpa only [Fin.addCases_left] using Ne.symm (asep a))
            (fun a=>by simpa only [Fin.addCases_right] using Ne.symm (msep a)) a)
        let q : Fin 1→Fin B.q := fun _=>m₀
        let pick : Fin (B.k m₀)→Sigma (fun i : Fin 1=>Fin (B.k (q i)+1)) := fun a=>⟨0,a.succ⟩
        let Q := joinVectors R' T
        have qi := AwgnFieldProjection.independent_orthogonal_join R' T ni' (B.tail_independent m₀)
          (fun a t=>mix _ ((dot_comm _ _).trans (az t)) (JT · t)
            ((dot_comm _ _).trans (B.ed m₀ t.succ b)) a)
        have qw a b : dot (P.W0 a) (Q b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
          (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using nw a b)
          (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right] using TW a b) b
        exact B.history_covers_full_span q (fun _ _ _=>Subsingleton.elim _ _) pick P sp y yl (by omega)
          U' mm mi' (fun _ a=>sep _ (jA m₀ mi a) (jM m₀ mk a) (Ne.symm (B.da b m₀ a)))
          (fun a=>sep _ (H.fdis a) (RH.fdis a) (Ne.symm (B.df b a))) qi qw
          (fun a b=>zero (Q a) b) (fun _ a=>by
            change dot (Q a) (P.cov m₀).pk.val=0
            have e : (P.cov m₀).pk.val=(fun _=>0) := e0
            rw [e];exact AwgnFieldProjection.dot_zero_right _)
      · apply Or.inr;apply Or.inr;apply Or.inl
        exact B.history_cover_guard_triangle_zero_retained m₀ b P K0 sp y yl (by omega) La Ra time δ ds X' Y e0 yz
          H.mem H.inj RH.mem RH.inj ma (fun a b=>Ne.symm (jM m₀ mk b a)) (fun a=>Ne.symm (msep a))
          H.fdis RH.fdis (jA m₀ mi) asep H.pInd H.pW RH.pInd RH.pW Ip.pTail Eb Ip.pJ ED dC dB
          (fun a=>(dot_comm _ _).trans (Kp.pJ a)) az' jz' r' u' rp' up' eq bi (by
            intro Stage η es XX a
            let N := entryJoin3 A (B.A m₀) (fun _ : Fin 1=>B.D b)
            have sep Z' (aa : ∀ j,Z'≠A j) (ca : ∀ j,Z'≠B.A m₀ j) (ba : Z'≠B.D b) j : Z'≠N j :=
              Fin.addCases (motive:=fun j=>Z'≠N j)
                (fun j=>Fin.addCases (motive:=fun j=>Z'≠N (Fin.castAdd 1 j))
                  (fun j=>by simpa only [N,entryJoin3_left] using aa j)
                  (fun j=>by simpa only [N,entryJoin3_middle] using ca j) j)
                (fun _=>by simpa only [N,entryJoin3_right] using ba) j
            exact B.mixed_pair_historical_cross P k g kz r rp cd Stage η es XX
              (fun u=>sep _ (jA k (Ne.symm ik) u) (B.dis k m₀ (Ne.symm mk) u) (Ne.symm (B.da b k u)))
              (sep _ gA (B.da g m₀) (fun e=>bg (B.di e.symm))) sp a)
      · apply Or.inr;apply Or.inr;apply Or.inl
        have tc t : La.σ t=Ra'.σ t := rfl
        let X0 : HistoricalCompactOn (La.withExactScheduleSix Ra'.σ tc) P.W0 ω v δ := X'
        exact B.history_cover_guard_triangle_zero_retained m₀ b P K0 sp y yl (by omega) Ra' La tc δ ds Y X0 e0 yz
          RH.mem RH.inj H.mem H.inj (fun a b=>Ne.symm (ma b a)) (fun a b=>Ne.symm (jA m₀ mi b a)) (fun a=>Ne.symm (asep a))
          RH.fdis H.fdis (jM m₀ mk) msep RH.pInd RH.pW H.pInd H.pW Kp.pTail Db Kp.pJ
          (fun a b=>(dot_comm _ _).trans (ED b a)) eC eB
          (fun a=>(dot_comm _ _).trans (Ip.pJ a)) az' jz' r' u' rp' up' eq bi (by
            intro Stage η es XX a
            let N := entryJoin3 M (B.A m₀) (fun _ : Fin 1=>B.D b)
            have sep Z' (aa : ∀ j,Z'≠M j) (ca : ∀ j,Z'≠B.A m₀ j) (ba : Z'≠B.D b) j : Z'≠N j :=
              Fin.addCases (motive:=fun j=>Z'≠N j)
                (fun j=>Fin.addCases (motive:=fun j=>Z'≠N (Fin.castAdd 1 j))
                  (fun j=>by simpa only [N,entryJoin3_left] using aa j)
                  (fun j=>by simpa only [N,entryJoin3_middle] using ca j) j)
                (fun _=>by simpa only [N,entryJoin3_right] using ba) j
            exact B.mixed_pair_historical_cross P i d iz u up ab Stage η es XX
              (fun u=>sep _ (jM i ik u) (B.dis i m₀ (Ne.symm mi) u) (Ne.symm (B.da b i u)))
              (sep _ dM (B.da d m₀) (fun e=>bd (B.di e.symm))) sp a)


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
