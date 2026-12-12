import AWGNFourteenthHistoryDisjointPurePairRetainedFullSpan
import AWGNFourteenthHistoryAbsorbsCoverFamilyRetainedFullSpan
import AWGNFourteenthHistoryCoversLine
import AWGNFourteenthThreeRetainedTailPick
import AWGNFourteenthTwoRetainedTailPick

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

private theorem all_three_sum (v : Fin 3→Nat) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    v i+v j+v k=v 0+v 1+v 2 := by
  have eq : ∀ t : Fin 3,t=0∨t=1∨t=2 := by decide
  rcases eq i with rfl|rfl|rfl <;> rcases eq j with rfl|rfl|rfl <;> rcases eq k with rfl|rfl|rfl
  all_goals first | contradiction | omega

set_option maxHeartbeats 29000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_three_covers_rank_six_line_full_closure {m n f h a e : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (j k l : Fin B.q) (jk : j≠k) (jl : j≠l) (kl : k≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : e+((B.k j+B.k k)+B.k l)=6)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (mem : ∀ a,A a∈base) (inj : Function.Injective A) (fdis : ∀ u a,B.F u≠A a)
    (cd : ∀ z,z=j∨z=k∨z=l→∀ u a,B.A z u≠A a)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0) (ey : ∀ a b,dot (E a) (y b)=0)
    (ep : ∀ z,z=j∨z=k∨z=l→∀ a,dot (E a) (P.cov z).pk.val=0)
    (et : ∀ z,z=j∨z=k∨z=l→∀ a b,dot (E a) (v (B.A z b))=0)
    (cross : ∀ u z : Fin B.q,
      (u=j∨u=k∨u=l) → (z=j∨z=k∨z=l) →
      ∀ δ : Nat→Nat,StrictSteps δ →
      ∀ R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.opposedSites u z) (B.opposedProbes u z (P.cov z).pk.val),
      ∀ Y : HistoricalCompactOn R' P.W0 ω v δ,
      ∀ φ : Nat→Nat,StrictSteps φ → (∀ t,R'.σ (δ t)=L.σ (φ t)) → ∀ a,dot (E a) Y.val=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  let I := threeRetainedOwners j k l
  let pick := threeRetainedTailPick B.k j k l
  have Ii := threeRetainedOwners_injective jk jl kl
  have own a : I a=j∨I a=k∨I a=l := by
    rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have sum (u v w : Fin 3) (uv : u≠v) (uw : u≠w) (vw : v≠w) :
      B.k (I u)+B.k (I v)+B.k (I w)=B.k j+B.k k+B.k l :=
    all_three_sum (fun a=>B.k (I a)) u v w uv uw vw
  let T := fun a=>v (B.A (I (pick a).1) (pick a).2)
  let Q := joinVectors E T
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
  have qi : CoordinateIndependent Q := AwgnFieldProjection.independent_orthogonal_join _ _ ei
    (B.three_retained_tail_pick_independent j k l jk jl kl)
    (fun a b=>et _ (own _) a (pick b).2)
  have qw a b : dot (P.W0 a) (Q b)=0 :=
    Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
      (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using ew a b)
      (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right] using tw a b) b
  have glue x (ex : ∀ a,dot (E a) x=0) (tx : ∀ b,dot (T b) x=0) a : dot (Q a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) x=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using ex a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using tx a) a
  rcases B.history_covers_line I Ii pick P sp y yl (by omega) L mem inj
    (fun a=>cd (I a) (own a)) fdis qi qw
    (fun a b=>glue _ (ey · b) (ty · b) a)
    (fun a=>glue _ (ep _ (own a)) (tp · (I a))) with win|⟨σ,ss,X,p,q,pq,pz,qz,t,tP,eq,ext,fy⟩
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
      have Jown z : J z=j∨J z=k∨J z=l :=
        Fin.cases (motive:=fun z=>J z=j∨J z=k∨J z=l) (own a) (fun _=>own b) z
      have Jv z : I v≠J z := Fin.cases (motive:=fun z=>I v≠J z)
        (fun e=>av (Ii e.symm)) (fun _ e=>bv (Ii e.symm)) z
      have kr := sum v a b (Ne.symm av) (Ne.symm bv) an
      have JJ := twoRetainedOwners_injective (fun e=>an (Ii e))
      exact B.history_absorbs_cover_family_retained_full_span J JJ (I v) Jv pickJ
        (B.two_retained_tail_pick_independent (I a) (I b) (fun e=>an (Ii e))) P K0 sp y yl (by omega)
        L mem inj (cd (I v) (own v)) (fun z=>cd (J z) (Jown z)) fdis ei ew ey
        (et _ (own v)) (fun z=>et _ (Jown z)) (ep _ (own v))
        (fun z=>ep _ (Jown z))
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
        have vr : v≠z := fun e=>vz (congrArg Fin.succ e)
        have ne : I v≠I z := fun e=>vr (Ii e)
        have mi : I m₀≠I v := fun e=>mv (Ii e)
        have mj : I m₀≠I z := fun e=>mz (Ii e)
        have rk := sum v z m₀ vr (Ne.symm mv) (Ne.symm mz)
        exact B.history_disjoint_pure_pair_retained_full_span (I v) (I z) (I m₀) ne (Ne.symm mi) (Ne.symm mj)
          P K0 sp y yl (by omega) L mem inj (cd _ (own v)) (cd _ (own z)) (cd _ (own m₀)) fdis ei ew ey
          (et _ (own v)) (et _ (own z)) (et _ (own m₀)) (ep _ (own z)) (ep _ (own m₀))
          σ ss X az bz t tP eq (cross _ _ (own v) (own z))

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
