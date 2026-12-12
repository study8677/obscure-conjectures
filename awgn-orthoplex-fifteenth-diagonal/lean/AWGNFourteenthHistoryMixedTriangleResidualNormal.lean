import AWGNMixedPairThreeSpaceShortTriangle
import AWGNFourteenthRankThreeInitialMixedPairUntilShortSecondary

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot joinVectors coordinates CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.mixed_pair_secondary_triangle_normal
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i k l : Fin B.q) (ki : k≠i) (li : l≠i) (kl : k≠l)
    (d : Fin B.b) (G : Fin 2→Fin B.b) (Gi : Function.Injective G)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ j a,RealConverges (fun t=>Z t (B.F j) a) (y j a))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : B.k i+(B.k k+B.k l)=3)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0)
    (dg : ∀ a,dot (v (B.D d)) (v (B.D (G a)))=0)
    (H : LowOneGuardInitialActivationSevenResidual B i k d P y)
    (σ : Nat→Nat) (X : HistoricalCompactOn H.stage P.W0 ω v σ) :
    let M := (Fin.cases X.val (fun j=>(P.cov (twoRetainedOwners k l j)).pk.val) : Fin 3→Fin (n+7)→R)
    let D := fun a=>v (B.D (G a))
    ∃ N : Fin (n+4)→Fin (n+7)→R,
      CoordinateIndependent N ∧ (∀ a j,dot (N a) (M j)=0) ∧
      (∀ a j,dot (N a) (D j)=0) ∧ CoordinateIndependent D := by
  intro M D
  let I := twoRetainedOwners k l
  let pick := twoRetainedTailPick B.k k l
  have hi a : I a≠i := Fin.cases (motive:=fun a=>I a≠i) ki (fun _=>li) a
  let stage (a : Fin 2) := Classical.choice
    (B.low_one_guard_initial_activation i (I a) (Ne.symm (hi a)) d P iz u up ab K0 sp y yl)
  let E := B.activatesOneProbes i d
  let T := fun a=>v (B.A (I (pick a).1) (pick a).2)
  let Q := joinVectors E T
  have geo := simplex_family_compact_pair_geometry (fun a=>B.k a+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a=>⟨I (pick a).1,(pick a).2⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have mp a b : dot (T a) (P.cov b).pk.val=0 := by
    simpa only [T,Fin.addCases_left] using geo.2.1 a (Fin.castAdd f b)
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have wn U (um : U∈base) a : dot (P.W0 a) (v U)=0 := geom.2.1 _ um _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ um) a
  have qi : CoordinateIndependent Q := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd
    (B.two_retained_tail_pick_independent k l kl) (fun a b=>(stage (pick b).1).pTail a (pick b).2)
  have all (x : Fin (n+7)→R) (e : ∀ a,dot (E a) x=0) (t : ∀ a,dot (T a) x=0) a :
      dot (Q a) x=0 := Fin.addCases (motive:=fun a=>dot (Q a) x=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using e a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using t a) a
  have qw a b : dot (P.W0 a) (Q b)=0 := (AwgnFieldProjection.dot_comm _ _).trans
    (all _ (fun b=>(AwgnFieldProjection.dot_comm _ _).trans (H.pW a b))
      (fun b=>(AwgnFieldProjection.dot_comm _ _).trans (wn _ (B.am _ (pick b).2) a)) b)
  have ct a : dot (T a) X.val=0 :=
    X.orthogonalPositiveCore (B.A (I (pick a).1)) (B.am _) (B.az _) ((stage (pick a).1).jdis)
      (B.l _) (B.lp _) (B.lz _) (pick a).2
  have qm a j : dot (Q a) (M j)=0 := Fin.cases (motive:=fun j=>dot (Q a) (M j)=0)
    (all _ X.orthE ct a) (fun j=>all _ (stage j).pJ (mp · (I j)) a) j
  have wm a j : dot (P.W0 a) (M j)=0 := Fin.cases (motive:=fun j=>dot (P.W0 a) (M j)=0)
    (X.orthW a) (fun j=>(P.cov (I j)).pk.Wval a) j
  have eg j a : dot (E a) (D j)=0 := Fin.addCases (motive:=fun a=>dot (E a) (D j)=0)
    (fun a=>by simpa only [D,E,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ (G j))
    (fun _=>by simpa only [D,E,activatesOneProbes,joinVectors,Fin.addCases_right] using dg j) a
  have qd a j : dot (Q a) (D j)=0 := all _ (eg j) (fun b=>B.ed _ (pick b).2 (G j)) a
  let V := joinVectors P.W0 Q
  have vi := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 qi qw
  have len : n+4=n+((B.k i+1)+(B.k k+B.k l)) := by omega
  let N := fun a : Fin (n+4)=>V (Fin.cast len a)
  have no x (hw : ∀ a,dot (P.W0 a) x=0) (hq : ∀ a,dot (Q a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun t=>dot (V t) x=0)
      (fun t=>by simpa only [V,joinVectors,Fin.addCases_left] using hw t)
      (fun t=>by simpa only [V,joinVectors,Fin.addCases_right] using hq t) (Fin.cast len a)
  exact ⟨N,independent_rows_cast len V vi,fun a j=>no _ (wm · j) (qm · j) a,
    fun a j=>no _ (wn _ (B.dm (G j))) (qd · j) a,independent_injective_owner_subframe _ B.dd G Gi⟩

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
