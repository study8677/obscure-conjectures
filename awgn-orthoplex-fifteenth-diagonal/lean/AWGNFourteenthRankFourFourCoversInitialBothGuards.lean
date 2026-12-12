import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthHistoryCoversLine
import AWGNFourteenthHistoryAbsorbsCoverFamilyRetainedFullSpan
import AWGNFourteenthRankFourAllGuardsThenDisjointPureRetainedFullSpan
import AWGNFourteenthThreeRetainedTailPick
import AWGNFourteenthFourTailRankExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)

private theorem rank_four_three_other_covers {q : Nat} (hq : q=4) (i : Fin q) :
    ∃ j k l,j≠i ∧ k≠i ∧ l≠i ∧ j≠k ∧ j≠l ∧ k≠l := by
  subst q
  exact (by decide : ∀ i : Fin 4,∃ j k l,j≠i ∧ k≠i ∧ l≠i ∧ j≠k ∧ j≠l ∧ k≠l) i

set_option maxHeartbeats 26000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_four_covers_initial_both_guards {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=4) (hb : B.b=2) (ha : B.a=4) (count : base.length=h+f)
    (i : Fin B.q)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (iz : (P.cov i).pk.weight=0) (u : Fin B.b→R) (up : ∀ a,0<u a)
    (ab : (P.cov i).pk.val=(fun a=> -(coordinates (fun d=>v (B.D d)) u a))) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  classical
  obtain ⟨j,k,l,ji,ki,li,jk,jl,kl⟩ := rank_four_three_other_covers hq i
  let I := threeRetainedOwners j k l
  let pick := threeRetainedTailPick B.k j k l
  have Ii := threeRetainedOwners_injective jk jl kl
  have ni a : I a≠i :=
    Fin.cases (motive:=fun a=>I a≠i) ji (Fin.cases (motive:=fun a=>I a.succ≠i) ki (fun _=>li)) a
  let stage (z : Fin B.q) (zi : z≠i) :=
    Classical.choice (B.low_all_guards_initial_activation i z (Ne.symm zi) P iz u up ab K0 sp y yl)
  let H := stage j ji
  let L := H.stage.castSites (B.allSitesSuccLen i)
  let cast := Fin.cast (B.allSitesSuccLen i).symm
  let E := B.activatesAllProbes i
  let T := fun a=>v (B.A (I (pick a).1) (pick a).2)
  let Q := joinVectors E T
  have mem a := H.mem (cast a)
  have inj : Function.Injective (fun a=>B.activatesAllSites i (cast a)) := fun _ _ h=>
    Fin.ext (congrArg (fun a : Fin ((B.k i+1)+B.b)=>a.val) (H.inj h))
  have sep z (zi : z≠i) a b := (stage z zi).jdis a (cast b)
  have fdis a b := H.fdis a (cast b)
  have geom := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a=>⟨I (pick a).1,(pick a).2⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tp a b : dot (T a) (P.cov b).pk.val=0 := by
    simpa only [T,Fin.addCases_left] using geom.2.1 a (Fin.castAdd f b)
  have ty a b : dot (T a) (y b)=0 := by
    simpa only [T,Fin.addCases_right] using geom.2.1 a (Fin.natAdd B.q b)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have tw a b : dot (P.W0 a) (T b)=0 := geo.2.1 _ (B.am _ (pick b).2) _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am _ (pick b).2)) a
  have qi : CoordinateIndependent Q := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd
    (B.three_retained_tail_pick_independent j k l jk jl kl)
    (fun a b=>(stage (I (pick b).1) (ni _)).pTail a (pick b).2)
  have qw a b : dot (P.W0 a) (Q b)=0 :=
    Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
      (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using H.pW a b)
      (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right] using tw a b) b
  have glue x (ex : ∀ a,dot (E a) x=0) (tx : ∀ b,dot (T b) x=0) a : dot (Q a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) x=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using ex a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using tx a) a
  have rk := (B.four_tail_rank_exact hq count i j k l (Ne.symm ji) (Ne.symm ki) (Ne.symm li) jk jl kl).trans ha
  rcases B.history_covers_line I Ii pick P sp y yl (by omega) L mem inj
    (fun a=>sep (I a) (ni a)) fdis qi qw
    (fun a b=>glue _ (H.pY · b) (ty · b) a)
    (fun a=>glue _ (stage (I a) (ni a)).pJ (tp · (I a))) with win|⟨σ,ss,X,p,q,pq,pz,qz,t,tP,eq,ext,fy⟩
  · exact Or.inl (by simpa only [show 4+f-1=3+f by omega] using win)
  · apply Or.inr
    let V : Fin 4→Fin (n+7)→R := Fin.cases X.val (fun a=>(P.cov (I a)).pk.val)
    let w : Fin 4→R := Fin.cases X.weight (fun a=>(P.cov (I a)).pk.weight)
    have other (v : Fin 3) : ∃ a b,a≠v ∧ b≠v ∧ a≠b :=
      (by decide : ∀ v : Fin 3,∃ a b,a≠v ∧ b≠v ∧ a≠b) v
    have head (v : Fin 3) (r : R) (rp : 0<r) (xz : X.weight=0) (vz : (P.cov (I v)).pk.weight=0)
        (anti : ∀ a,X.val a+r*(P.cov (I v)).pk.val a=0)
        (pr : ∀ t,t≠v→dot (P.cov (I v)).pk.val (P.cov (I t)).pk.val=0)
        (yP : ∀ a,dot (P.cov (I v)).pk.val (y a)=0) :
        Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
      obtain ⟨a,b,av,bv,an⟩ := other v
      let J := twoRetainedOwners (I a) (I b)
      let pickJ := twoRetainedTailPick B.k (I a) (I b)
      have Jn z : J z≠i := Fin.cases (motive:=fun z=>J z≠i) (ni a) (fun _=>ni b) z
      have Jv z : I v≠J z := Fin.cases (motive:=fun z=>I v≠J z)
        (fun e=>av (Ii e.symm)) (fun _ e=>bv (Ii e.symm)) z
      have r0 := (B.four_tail_rank_exact hq count i (I v) (I a) (I b) (Ne.symm (ni v)) (Ne.symm (ni a))
        (Ne.symm (ni b)) (Jv 0) (Jv 1) (fun e=>an (Ii e))).trans ha
      have JJ := twoRetainedOwners_injective (fun e=>an (Ii e))
      exact B.history_absorbs_cover_family_retained_full_span J JJ (I v) Jv pickJ
        (B.two_retained_tail_pick_independent (I a) (I b) (fun e=>an (Ii e))) P K0 sp y yl (by omega)
        L mem inj (sep (I v) (ni v)) (fun z=>sep (J z) (Jn z)) fdis H.pInd H.pW H.pY
        (stage (I v) (ni v)).pTail (fun z=>(stage (J z) (Jn z)).pTail) (stage (I v) (ni v)).pJ
        (fun z=>(stage (J z) (Jn z)).pJ)
        (fun z=>Fin.cases (motive:=fun z=>dot (P.cov (I v)).pk.val (P.cov (J z)).pk.val=0)
          (pr a av) (fun _=>pr b bv) z) yP σ ss X xz vz r rp anti
    revert q pq pz qz eq ext fy
    refine Fin.cases (motive:=fun p=>∀ q,p≠q→w p=0→w q=0→(∀ a,V p a+t*V q a=0)→
      (∀ a,a≠p→a≠q→dot (V p) (V a)=0 ∧ dot (V q) (V a)=0)→
      (∀ a,dot (V p) (y a)=0 ∧ dot (V q) (y a)=0)→_) ?_ ?_ p
    · intro q
      refine Fin.cases (motive:=fun q=>0≠q→w 0=0→w q=0→(∀ a,V 0 a+t*V q a=0)→
        (∀ a,a≠0→a≠q→dot (V 0) (V a)=0 ∧ dot (V q) (V a)=0)→
        (∀ a,dot (V 0) (y a)=0 ∧ dot (V q) (y a)=0)→_)
        (fun ne=>False.elim (ne rfl)) ?_ q
      intro v _ xz vz eq ext fy
      exact head v t tP xz vz eq (fun j ne=>(ext j.succ (Fin.succ_ne_zero _) (fun e=>ne (Fin.succ_inj.mp e))).2)
        (fun a=>(fy a).2)
    · intro v q
      refine Fin.cases (motive:=fun q=>v.succ≠q→w v.succ=0→w q=0→(∀ a,V v.succ a+t*V q a=0)→
        (∀ a,a≠v.succ→a≠q→dot (V v.succ) (V a)=0 ∧ dot (V q) (V a)=0)→
        (∀ a,dot (V v.succ) (y a)=0 ∧ dot (V q) (y a)=0)→_) ?_ ?_ q
      · intro _ vz xz eq ext fy
        let r := (1:R)/t
        have rp : 0<r := inverse_positive_of_positive _ tP
        have tn : t≠0 := by grind only
        have rt : r*t=1 := AwgnFieldToolkit.div_mul_cancel tn
        have anti a : X.val a+r*(P.cov (I v)).pk.val a=0 := by
          have h := eq a
          change (P.cov (I v)).pk.val a+t*X.val a=0 at h
          have e := congrArg (fun x:R=>r*x) h
          grind only
        exact head v r rp xz vz anti (fun j ne=>(ext j.succ (fun e=>ne (Fin.succ_inj.mp e)) (Fin.succ_ne_zero _)).1)
          (fun a=>(fy a).1)
      · intro z vz az bz eq _ _
        obtain ⟨m₀,mv,mz⟩ := (by decide : ∀ v z : Fin 3,∃ m,m≠v∧m≠z) v z
        have ne : I v≠I z := fun e=>vz (congrArg Fin.succ (Ii e))
        have mi : I m₀≠I v := fun e=>mv (Ii e)
        have mj : I m₀≠I z := fun e=>mz (Ii e)
        have rk := (B.four_tail_rank_exact hq count i (I v) (I z) (I m₀)
          (Ne.symm (ni v)) (Ne.symm (ni z)) (Ne.symm (ni m₀)) ne (Ne.symm mi) (Ne.symm mj)).trans ha
        exact B.rank_four_all_guards_then_disjoint_pure_retained_full_span i (I v) (I z) (I m₀) (Ne.symm (ni v))
          (Ne.symm (ni z)) ne hb (ni m₀) mi mj P y yl K0 sp (by omega) iz u up ab az bz t tP eq

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
