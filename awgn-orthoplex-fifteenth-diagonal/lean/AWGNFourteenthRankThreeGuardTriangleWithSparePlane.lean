import AWGNHistoryRetainedGuardPlaneFullOrPair
import AWGNFourteenthRankThreeGuardTriangleExterior
import AWGNFourteenthRankThreeGuardTripleCalibrated

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors finSum)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 35000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_guard_triangle_one_retained_pair_and_guard {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (rk : (B.k i+B.k j)+B.k k=3) (d l : Fin B.b) (dl : d≠l)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)))
    (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d))))
    (jl : dot (P.cov j).pk.val (v (B.D l))=0)
    (dlv : dot (v (B.D d)) (v (B.D l))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let M := entryJoin3 (B.A i) (B.A j) (fun _ : Fin 1=>B.D d)
    let E := Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d))
      (joinVectors (fun a : Fin (B.k i)=>v (B.A i a.succ)) (fun a : Fin (B.k j)=>v (B.A j a.succ))))
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    OneMacroTerminalSevenResidual base Z B.F (f+1) ∨
    ∃ act : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M E,
      ∃ σ : Nat→Nat,∃ _ss : StrictSteps σ,∃ PA : HistoricalCompactOn act P.W0 ω v σ,
        let V : Fin 3→Fin (n+7)→R := Fin.cases (motive:=fun _=>Fin (n+7)→R) PA.val
          (Fin.cases (P.cov k).pk.val (fun _ : Fin 1=>v (B.D l)))
        let g : Fin 3→R := Fin.cases PA.weight (Fin.cases (P.cov k).pk.weight (fun _ : Fin 1=>(0:R)))
        ∃ a b : Fin 3,a≠b ∧ g a=0 ∧ g b=0 ∧ ∃ c : R,0<c ∧ (∀ u,V a u+c*V b u=0) ∧
          (∀ q,q≠a→q≠b→dot (V a) (V q)=0 ∧ dot (V b) (V q)=0) ∧
          (∀ q : Fin f,dot (V a) (y q)=0 ∧ dot (V b) (y q)=0) := by
  intro M₀ E₀
  let good := fun D=>D∈base
  let M := entryJoin3 (B.A i) (B.A j) (fun _ : Fin 1=>B.D d)
  let Tail := joinVectors (fun a : Fin (B.k i)=>v (B.A i a.succ)) (fun a : Fin (B.k j)=>v (B.A j a.succ))
  let E : Fin (((B.k i+B.k j)+1)+1)→Fin (n+7)→R :=
    Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d)) Tail)
  let T := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let Q := joinVectors E T
  obtain ⟨WQ,QI,Mg,Mi,⟨act⟩⟩ := B.rank_three_guard_triple_first_calibrated P i j k ij ik jk d iz jz tri ind K0 sp y yl
  obtain ⟨Ek,Ey⟩ := B.rank_three_guard_triangle_exterior P i j k ik jk d iz jz tri y yl
  let p := (P.cov k).pk
  let gg := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k k)=>⟨k,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun l=>(P.cov l).pk) y yl P.iw P.iv
  have pT a : dot (T a) p.val=0 := by simpa only [T,p,Fin.addCases_left] using gg.2.1 a (Fin.castAdd f k)
  have yT a j : dot (T a) (y j)=0 := by simpa only [T,Fin.addCases_right] using gg.2.1 a (Fin.natAdd B.q j)
  have pQ a : dot (Q a) p.val=0 := Fin.addCases (motive:=fun a=>dot (Q a) p.val=0)
    (fun a=>by simp only [Q,joinVectors,Fin.addCases_left];exact Ek a)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using pT a) a
  have yQ a j : dot (Q a) (y j)=0 := Fin.addCases (motive:=fun a=>dot (Q a) (y j)=0)
    (fun a=>by simp only [Q,joinVectors,Fin.addCases_left];exact Ey a j)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using yT a j) a
  have Msep X (xi : ∀ a,X≠B.A i a) (xj : ∀ a,X≠B.A j a) (xd : X≠B.D d) a : X≠M a := by
    refine Fin.addCases (motive:=fun a=>X≠M a) ?_ ?_ a
    · intro a
      refine Fin.addCases (motive:=fun a=>X≠M (Fin.castAdd 1 a)) ?_ ?_ a
      · intro a;simpa only [M,entryJoin3_left] using xi a
      · intro a;simpa only [M,entryJoin3_middle] using xj a
    · intro a;simpa only [M,entryJoin3_right] using xd
  have cm a : ∀ b,B.A k a≠M b := Msep _ (B.dis k i (Ne.symm ik) a) (B.dis k j (Ne.symm jk) a) (Ne.symm (B.da d k a))
  have fm a : ∀ b,B.F a≠M b := Msep _ (B.fa a i) (B.fa a j) (Ne.symm (B.df d a))
  have need (z : p.weight=0) :
      Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o good (B.A k) s K P.H P.Q P.S P.G P.frame v p) :=
    (P.cov k).centered P.WL P.frame (B.am k) z (B.lp k) (B.lm k) (B.lz k) (fun a=>P.iv _ (B.am k a))
  have gsep : ∀ a,B.D l≠M a := Msep _ (B.da l i) (B.da l j)
    (fun h=>dl (B.di h.symm))
  have qd a : dot (Q a) (v (B.D l))=0 := by
    refine Fin.addCases (motive:=fun a=>dot (Q a) (v (B.D l))=0) ?_ ?_ a
    · intro a
      rw [show Q (Fin.castAdd (B.k k) a)=E a from Fin.addCases_left a]
      refine Fin.cases (motive:=fun a=>dot (E a) (v (B.D l))=0) jl ?_ a
      intro a
      refine Fin.cases (motive:=fun a=>dot (E a.succ) (v (B.D l))=0) dlv ?_ a
      intro a
      exact Fin.addCases (motive:=fun a=>dot (Tail a) (v (B.D l))=0)
        (fun a=>by simpa only [Tail,joinVectors,Fin.addCases_left] using B.ed i a.succ l)
        (fun a=>by simpa only [Tail,joinVectors,Fin.addCases_right] using B.ed j a.succ l) a
    · intro a
      simpa only [Q,T,joinVectors,Fin.addCases_right] using B.ed k a.succ l
  have gn : ∃ j,v (B.D l) j≠0 := by
    apply Classical.byContradiction
    intro no
    let d : Fin B.b→R := fun i=>if i=l then 1 else 0
    have cz j : coordinates (fun i=>v (B.D i)) d j=0 := by
      change finSum (fun i=>d i*v (B.D i) j)=0
      have e : (fun i=>d i*v (B.D i) j)=(fun _=>0) := by
        funext i
        by_cases h : i=l
        · subst i
          have z : v (B.D l) j=0 := Classical.byContradiction (fun h=>no ⟨j,h⟩)
          rw [z,AwgnFieldToolkit.mul_zero]
        · simp only [d,h,ite_false,AwgnFieldToolkit.zero_mul]
      rw [e,AwgnFieldProjection.finSum_zero]
    have zero := B.dd d cz l
    simp only [d,ite_true] at zero
    grind only
  have res := history_retained_guard_plane_full_or_pair act p need T (fun i=>i.succ)
    (fun _=>rfl) (by omega) Mg Mi (B.am k) (B.ai k) (fun i j=>Ne.symm (cm j i)) (B.az k) (B.l k) (B.lp k) (B.lz k)
    (B.D l) (B.dm l) gsep (B.da l k) (B.dz l) gn B.F B.fm B.fi fm (fun a=>B.fa a k) (B.df l) y yl
    K0 sp P.WL P.iw P.iv QI WQ pQ qd yQ
  rcases res with win|win|⟨σ,ss,PA,pair⟩
  · exact Or.inl win
  · exact Or.inr (Or.inl win)
  · exact Or.inr (Or.inr ⟨act,σ,ss,PA,pair⟩)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
