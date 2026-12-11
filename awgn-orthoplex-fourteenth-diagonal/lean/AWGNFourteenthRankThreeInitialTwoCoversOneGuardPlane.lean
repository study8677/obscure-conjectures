import AWGNFourteenthGuardTripleGeneralStage
import AWGNFourteenthHistoryCoversPlaneWithSelectedGuards

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_two_covers_one_guard_plane {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k : Fin B.q) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (d : Fin B.b) (G : Fin 2→Fin B.b) (Gi : Function.Injective G) (gd : ∀ a,G a≠d) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)))
    (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d))))
    (rank : (B.k i+B.k j)+B.k k=3)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (qy : ∀ a,dot (P.cov j).pk.val (y a)=0)
    (dy : ∀ a,dot (v (B.D d)) (y a)=0)
    (qk : dot (P.cov j).pk.val (P.cov k).pk.val=0)
    (dk : dot (v (B.D d)) (P.cov k).pk.val=0)
    (qg : ∀ a,dot (P.cov j).pk.val (v (B.D (G a)))=0) (dg : ∀ a,dot (v (B.D d)) (v (B.D (G a)))=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    ∃ L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (entryJoin3 (B.A i) (B.A j) (fun _ : Fin 1=>B.D d))
        (Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d))
          (joinVectors (fun a : Fin (B.k i)=>v (B.A i a.succ)) (fun a : Fin (B.k j)=>v (B.A j a.succ))))),
      ∃ σ : Nat→Nat,∃ _ss : AwgnBisection.StrictSteps σ,∃ X : HistoricalCompactOn L P.W0 ω v σ,
        let p : Fin 2→Fin (n+7)→R := Fin.cases X.val (fun _ : Fin 1=>(P.cov k).pk.val)
        let w : Fin 2→R := Fin.cases X.weight (fun _ : Fin 1=>(P.cov k).pk.weight)
        let V : Fin (2+(2+f))→Fin (n+7)→R := Fin.addCases p (Fin.addCases (fun d=>v (B.D (G d))) y)
        let wgt : Fin (2+(2+f))→R := Fin.addCases w (Fin.addCases (fun _ : Fin 2=>(0:R)) (fun _ : Fin f=>1))
        ∃ (a : Nat) (J : Fin (a+1)→Fin (2+(2+f))) (c : Fin (a+1)→R),
          1≤a ∧ a≤2 ∧ Function.Injective J ∧ (∀ i,wgt (J i)=0) ∧ (∀ i,0<c i) ∧
          AwgnFieldProjection.coordinates (fun i=>V (J i)) c=(fun _=>0) ∧
          (∀ j,CoordinateIndependent (fun i=>V (J (omitFamilyIndex j i)))) ∧
          (∀ j,(∀ i,J i≠j)→∀ i,dot (V (J i)) (V j)=0) ∧
          (a=2→∀ j,(∀ i,J i≠j)→0<wgt j ∧ V j=(fun _=>0)) := by
  obtain ⟨EI,EW,ext,ag,ai,sep,⟨L⟩⟩ :=
    B.rank_guard_triple_general_stage P i j ij d iz jz tri ind K0 sp y yl
  let E : Fin ((B.k i+B.k j)+1+1)→Fin (n+7)→R := Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d))
    (joinVectors (fun a : Fin (B.k i)=>v (B.A i a.succ)) (fun a : Fin (B.k j)=>v (B.A j a.succ))))
  let I : Fin 1→Fin B.q := fun _=>k
  let pick : Fin (B.k k)→Sigma (fun a : Fin 1=>Fin (B.k (I a)+1)) := fun b=>⟨0,b.succ⟩
  have Ii : Function.Injective I := fun _ _ _=>Subsingleton.elim _ _
  let T (b : Fin (B.k k)) := v (B.A k b.succ)
  let Geo := fun (z : Fin B.q) (N : Nat) (picker : Fin N→Fin (B.k z+1))=>
    simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun a=>⟨z,picker a⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
  have MC z a b : dot (v (B.A z a)) (P.cov b).pk.val=0 := by
    simpa only [Fin.addCases_left] using (Geo z 1 (fun _=>a)).2.1 0 (Fin.castAdd f b)
  have MY z a b : dot (v (B.A z a)) (y b)=0 := by
    simpa only [Fin.addCases_right] using (Geo z 1 (fun _=>a)).2.1 0 (Fin.natAdd B.q b)
  have et a b : dot (E a) (T b)=0 := ext (T b)
    ((dot_comm _ _).trans (MC k b.succ j))
    ((dot_comm _ _).trans (B.ed k b.succ d))
    (fun t=>B.ao i k (Ne.symm ki) t.succ b.succ)
    (fun t=>B.ao j k (Ne.symm kj) t.succ b.succ) a
  let Q := joinVectors E T
  have qi : CoordinateIndependent Q :=
    AwgnFieldProjection.independent_orthogonal_join _ _ EI (B.tail_independent k) et
  have phy := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have tw a b : dot (P.W0 a) (T b)=0 := phy.2.1 _ (B.am k b.succ) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am _ b.succ)) a
  have qw a b : dot (P.W0 a) (Q b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using EW a b)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right] using tw a b) b
  have lift x (e : ∀ a,dot (E a) x=0) (t : ∀ a,dot (T a) x=0) a : dot (Q a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) x=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using e a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using t a) a
  have fy a b : dot (Q a) (y b)=0 := lift _
    (ext _ (qy b) (dy b) (fun t=>MY i t.succ b) (fun t=>MY j t.succ b))
    (fun t=>MY k t.succ b) a
  have ck a : dot (Q a) (P.cov k).pk.val=0 := lift _
    (ext _ qk dk (fun t=>MC i t.succ k) (fun t=>MC j t.succ k))
    (fun t=>MC k t.succ k) a
  have cg a d' : dot (Q a) (v (B.D (G d')))=0 := lift _
    (ext _ (qg d') (dg d') (fun t=>B.ed i t.succ (G d')) (fun t=>B.ed j t.succ (G d')))
    (fun t=>B.ed k t.succ (G d')) a
  have fdis a := sep _ (B.fa a i) (B.fa a j) (Ne.symm (B.df d a))
  have cdis b := sep _ (B.dis k i ki b) (B.dis k j kj b) (Ne.symm (B.da d k b))
  have gdis d' := sep _ (B.da (G d') i) (B.da (G d') j) (fun h=>gd d' (B.di h))
  rcases B.history_covers_plane_with_selected_guards I Ii pick P sp y yl (by omega) L ag ai
    (fun _=>cdis) fdis G Gi gdis qi qw fy (fun _=>ck) cg with win|⟨σ,ss,X,next⟩
  · exact Or.inl (by simpa only [show 2+(2+f)-2=2+f by omega] using win)
  · exact Or.inr ⟨L,σ,ss,X,next⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
