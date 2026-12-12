import AWGNAlignedTwoHistoryOppositionRetainedFamilyFullSpan
import AWGNAlignedTwoHistoryCoverFamilyLineSeven
import AWGNFourteenthTwoRetainedTailPick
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
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_two_disjoint_mixed_pairs_until_cover_opposition {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i k m₀ m₁ : Fin B.q) (ik : i≠k) (d g : Fin B.b) (dg : d≠g)
    (mi : m₀≠i) (mk : m₀≠k) (ni : m₁≠i) (nk : m₁≠k) (mn : m₀≠m₁)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : (B.k i+B.k k)+(B.k m₀+B.k m₁)=4)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0)
    (kz : (P.cov k).pk.weight=0) (r : R) (rp : 0<r)
    (cd : ∀ a,(P.cov k).pk.val a+r*v (B.D g) a=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) ∨
    ∃ (La : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
          (B.activatesOneSites i d) (B.activatesOneProbes i d))
      (Ra : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
          (B.activatesOneSites k g) (B.activatesOneProbes k g))
      (time : ∀ t,Ra.σ t=La.σ t) (δ : Nat→Nat) (_ds : StrictSteps δ)
      (X : HistoricalCompactOn La P.W0 ω v δ)
      (Y : HistoricalCompactOn (Ra.withExactScheduleSix La.σ time) P.W0 ω v δ),
      let I := twoRetainedOwners m₀ m₁
      let V : Fin 4→Fin (n+7)→R := Fin.cases X.val (Fin.cases Y.val (fun a=>(P.cov (I a)).pk.val))
      let w : Fin 4→R := Fin.cases X.weight (Fin.cases Y.weight (fun a=>(P.cov (I a)).pk.weight))
      ∃ p q : Fin 4,p≠q ∧ (2≤p.val ∨ 2≤q.val) ∧ w p=0 ∧ w q=0 ∧ ∃ r : R,0<r ∧
        (∀ a,V p a+r*V q a=0) ∧
        (∀ a,a≠p→a≠q→dot (V p) (V a)=0 ∧ dot (V q) (V a)=0) ∧
        (∀ a,dot (V p) (y a)=0 ∧ dot (V q) (y a)=0) := by
  classical
  obtain ⟨H⟩ := B.low_one_guard_initial_activation i k ik d P iz u up ab K0 sp y yl
  obtain ⟨RH,La,Ra,tEq,_,dis,ED⟩ := H.align_second_disjoint_guard g ik dg r rp kz cd K0 sp yl
  have time t : Ra.σ t=La.σ t := congrFun tEq.symm t
  let Ra' := Ra.withExactScheduleSix La.σ time
  obtain ⟨δ,ds,⟨X'⟩,⟨Y⟩⟩ := two_histories_compact_on_common_tail La Ra' P.WL
    H.mem H.inj RH.mem RH.inj sp ω v P.iw P.iv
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
  let I := twoRetainedOwners m₀ m₁
  let pick := twoRetainedTailPick B.k m₀ m₁
  have Ii := twoRetainedOwners_injective mn
  have ii a : I a≠i := Fin.cases (motive:=fun a=>I a≠i) mi (fun _=>ni) a
  have kk a : I a≠k := Fin.cases (motive:=fun a=>I a≠k) mk (fun _=>nk) a
  let Ip a := Classical.choice (B.low_one_guard_initial_activation i (I a) (Ne.symm (ii a)) d P iz u up ab K0 sp y yl)
  let Kp a := Classical.choice (B.low_one_guard_initial_activation k (I a) (Ne.symm (kk a)) g P kz r rp cd K0 sp y yl)
  let T := fun a=>v (B.A (I (pick a).1) (pick a).2)
  let V := joinVectors J T
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have TW a b : dot (P.W0 a) (T b)=0 :=
    geo.2.1 _ (B.am _ (pick b).2) _ _ (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am _ (pick b).2)) a
  have ta := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a=>⟨I (pick a).1,(pick a).2⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have TY a b : dot (T a) (y b)=0 := by
    simpa only [T,Fin.addCases_right] using ta.2.1 a (Fin.natAdd B.q b)
  have TC a b : dot (T a) (P.cov b).pk.val=0 := by
    simpa only [T,Fin.addCases_left] using ta.2.1 a (Fin.castAdd f b)
  have JT a b : dot (J a) (T b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (T b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left,T] using (Ip (pick b).1).pTail a (pick b).2)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right,T] using (Kp (pick b).1).pTail a (pick b).2) a
  have VI : CoordinateIndependent V :=
    AwgnFieldProjection.independent_orthogonal_join _ _ Ji (B.two_retained_tail_pick_independent m₀ m₁ mn) JT
  have VW a b : dot (P.W0 a) (V b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (V b)=0)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_left] using JW a b)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_right] using TW a b) b
  have ax b : dot (T b) X'.val=0 :=
    X'.orthogonalPositiveCore (B.A (I (pick b).1)) (B.am _) (B.az _) (Ip (pick b).1).jdis
      (B.l _) (B.lp _) (B.lz _) (pick b).2
  have az b : dot (T b) Y.val=0 :=
    Y.orthogonalPositiveCore (B.A (I (pick b).1)) (B.am _) (B.az _) (Kp (pick b).1).jdis
      (B.l _) (B.lp _) (B.lz _) (pick b).2
  have Jc t a : dot (J a) (P.cov (I t)).pk.val=0 := Fin.addCases (motive:=fun a=>dot (J a) (P.cov (I t)).pk.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using (Ip t).pJ a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using (Kp t).pJ a) a
  have ext (x : Fin (n+7)→R) (jx : ∀ a,dot (J a) x=0) (tx : ∀ a,dot (T a) x=0) a : dot (V a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (V a) x=0)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_left] using jx a)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_right] using tx a) a
  let N₀ := joinVectors P.W0 V
  have N₀i := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 VI VW
  have len : n+6=n+(((B.k i+1)+(B.k k+1))+(B.k m₀+B.k m₁)) := by omega
  let N := fun a : Fin (n+6)=>N₀ (Fin.cast len a)
  have Nind := independent_rows_cast len N₀ N₀i
  have nor x (w : ∀ a,dot (P.W0 a) x=0) (v : ∀ a,dot (V a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (N₀ a) x=0)
      (fun a=>by simpa only [N₀,joinVectors,Fin.addCases_left] using w a)
      (fun a=>by simpa only [N₀,joinVectors,Fin.addCases_right] using v a) (Fin.cast len a)
  rcases aligned_two_history_cover_family_line_seven La Ra time δ ds X' Y H.mem RH.mem
    ma (fun a=>B.k (I a)) (fun a=>B.A (I a)) (fun a=>B.am (I a))
    (fun a=>(Ip a).jdis) (fun a=>(Kp a).jdis) (fun a b ne=>B.dis (I a) (I b) (fun h=>ne (Ii h)))
    (fun a=>(P.cov (I a)).pk) B.F B.fm B.fi H.fdis RH.fdis (fun a b=>B.fa a (I b)) y yl N Nind
    (nor _ X'.orthW (ext _ JX ax)) (nor _ Y.orthW (ext _ JZ az))
    (fun a=>nor _ (P.cov (I a)).pk.Wval (ext _ (Jc a) (TC · (I a))))
    (fun a b=>nor _ (fun a=>geo.2.2 _ (B.fm b) _ (yl b) a) (ext _ (JY · b) (TY · b)) a) sp with win|next
  · exact Or.inl (by simpa only [show 4+f-1=3+f by omega] using win)
  · let C : Fin 4→Fin (n+7)→R := Fin.cases X'.val (Fin.cases Y.val (fun a=>(P.cov (I a)).pk.val))
    let w : Fin 4→R := Fin.cases X'.weight (Fin.cases Y.weight (fun a=>(P.cov (I a)).pk.weight))
    obtain ⟨p,q,pq,pz,qz,c,cp,eq,orth,fy⟩ := next
    have eq' : ∀ a,C p a+c*C q a=0 := eq
    by_cases cover : 2≤p.val ∨ 2≤q.val
    · exact Or.inr (Or.inr ⟨La,Ra,time,δ,ds,X',Y,p,q,pq,cover,pz,qz,c,cp,eq,orth,fy⟩)
    · have low (a : Fin 4) (h : a.val<2) := (by decide : ∀ a : Fin 4,a.val<2→a=0∨a=1) a h
      have pn : p.val<2 := Nat.lt_of_not_ge (fun h=>cover (Or.inl h))
      have qn : q.val<2 := Nat.lt_of_not_ge (fun h=>cover (Or.inr h))
      have pack : ∃ r : R,0<r ∧ X'.weight=0 ∧ Y.weight=0 ∧
          (∀ a,C 0 a+r*C 1 a=0) ∧
          (∀ a : Fin 2,dot (C 1) (C a.succ.succ)=0) ∧ (∀ a,dot (C 1) (y a)=0) := by
        have diff (a : Fin 2) : a.succ.succ≠(0 : Fin 4) ∧ a.succ.succ≠(1 : Fin 4) :=
          (by decide : ∀ a : Fin 2,a.succ.succ≠(0 : Fin 4) ∧ a.succ.succ≠(1 : Fin 4)) a
        rcases low p pn with rfl|rfl <;> rcases low q qn with rfl|rfl
        · exact (pq rfl).elim
        · exact ⟨c,cp,pz,qz,eq',fun a=>(orth a.succ.succ (diff a).1 (diff a).2).2,fun a=>(fy a).2⟩
        · have sw : CompactPlaneOpposedPair
              (Fin.cases X'.val (Fin.cases Y.val (fun _ : Fin 1=>C 2)))
              (Fin.cases X'.weight (Fin.cases Y.weight (fun _ : Fin 1=>w 2))) 1 0 := ⟨pz,qz,c,cp,eq'⟩
          obtain ⟨_,_,r,rp,op⟩ := sw.swap
          exact ⟨r,rp,qz,pz,op,fun a=>(orth a.succ.succ (diff a).2 (diff a).1).1,fun a=>(fy a).1⟩
        · exact (pq rfl).elim
      obtain ⟨r,rp,xw,yw,op,yp,yy⟩ := pack
      have rel : X'.val=(fun a=> -(r*Y.val a)) := by
        funext a
        have e : X'.val a+r*Y.val a=0 := op a
        grind only
      have dim : ((B.k i+1)+(B.k k+1))+1+(B.k m₀+B.k m₁)=7 := by omega
      exact Or.inr (Or.inl (aligned_two_history_exact_opposition_retained_family_full_span
        La Ra time δ ds X' Y (by omega) (by omega) H.mem RH.mem H.inj RH.inj ma
        (fun a=>B.k (I a)) (fun a=>B.A (I a)) (fun a=>B.am (I a))
        (fun a=>(Ip a).jdis) (fun a=>(Kp a).jdis)
        (fun a b ne=>B.dis (I a) (I b) (fun h=>ne (Ii h)))
        (fun a=>B.az (I a)) (fun a=>B.l (I a)) (fun a=>B.lp (I a)) (fun a=>B.lz (I a))
        (fun a=>(P.cov (I a)).pk) pick B.F B.fm B.fi H.fdis RH.fdis (fun a b=>B.fa a (I b)) y yl
        dim Ji JW JZ JY yy xw yw r rp rel JT
        (fun a=>(dot_comm _ _).trans (az a)) (fun a j=>Jc j a) yp
        (B.two_retained_tail_pick_independent m₀ m₁ mn) TW TY (fun a j=>TC a (I j)) P.WL sp P.iw P.iv))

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
