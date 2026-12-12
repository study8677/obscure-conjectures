import AWGNFourteenthPureTriangleCalibratedStage
import AWGNFourteenthHistoryCoversFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.pure_triangle_two_retained_terminal {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (I : Fin 3→Fin B.q) (Ii : Function.Injective I) (Iz : ∀ i,(P.cov (I i)).pk.weight=0)
    (c : Fin 3→R) (cp : ∀ i,0<c i) (cz : coordinates (fun i=>(P.cov (I i)).pk.val) c=(fun _=>0))
    (l r : Fin B.q) (lr : l≠r) (li : ∀ a,l≠I a) (ri : ∀ a,r≠I a)
    (rank : ((B.k (I 0)+B.k (I 1))+B.k (I 2))+(B.k l+B.k r)=5)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  obtain ⟨E,EI,EW,EY,ET,EP,ag,ai,fd,cd,⟨L⟩⟩ :=
    B.pure_triangle_calibrated_stage_seven P I Ii Iz c cp cz K0 sp y yl
  let J : Fin 2→Fin B.q := Fin.cases l (fun _ : Fin 1=>r)
  have Ji : Function.Injective J := by
    intro a b eq
    have Z : ∀ (a b : Fin 2), (a=0 ∨ a=1) ∧ (b=0 ∨ b=1) := by decide
    rcases Z a b with ⟨h|h,k|k⟩ <;> subst a <;> subst b
    · rfl
    · exact False.elim (lr eq)
    · exact False.elim (lr eq.symm)
    · rfl
  have ji j : ∀ a,J j≠I a := Fin.cases (motive:=fun j=>∀ a,J j≠I a) li (fun _=>ri) j
  let pick : Fin (B.k l+B.k r)→Sigma (fun i : Fin 2=>Fin (B.k (J i)+1)) :=
    Fin.addCases (fun a : Fin (B.k l)=>⟨0,a.succ⟩) (fun a : Fin (B.k r)=>⟨1,a.succ⟩)
  let T := fun u=>v (B.A (J (pick u).1) (pick u).2)
  let TL := fun u : Fin (B.k l)=>v (B.A l u.succ)
  let TR := fun u : Fin (B.k r)=>v (B.A r u.succ)
  have tEq : T=joinVectors TL TR := by
    funext u
    exact Fin.addCases (motive:=fun u=>T u=joinVectors TL TR u)
      (fun u=>by
        have hk : pick (Fin.castAdd (B.k r) u)=⟨0,u.succ⟩ := Fin.addCases_left _
        rw [show T (Fin.castAdd (B.k r) u)=TL u by unfold T;rw [hk];rfl]
        simp only [joinVectors,Fin.addCases_left])
      (fun u=>by
        have hk : pick (Fin.natAdd (B.k l) u)=⟨1,u.succ⟩ := Fin.addCases_right _
        rw [show T (Fin.natAdd (B.k l) u)=TR u by unfold T;rw [hk];rfl]
        simp only [joinVectors,Fin.addCases_right]) u
  have ti : CoordinateIndependent T := tEq ▸
    AwgnFieldProjection.independent_orthogonal_join _ _ (B.tail_independent l) (B.tail_independent r)
      (fun a b=>B.ao l r lr a.succ b.succ)
  have et a b : dot (E a) (T b)=0 := ET (J (pick b).1) (ji (pick b).1) a (pick b).2
  let Q := joinVectors E T
  have QI : CoordinateIndependent Q := AwgnFieldProjection.independent_orthogonal_join _ _ EI ti et
  have geom := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun b=>⟨J (pick b).1,(pick b).2⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
  have phy := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have tw a b : dot (P.W0 a) (T b)=0 := phy.2.1 _ (B.am _ (pick b).2) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am _ (pick b).2)) a
  have ty a b : dot (T a) (y b)=0 := by
    simpa only [T,Fin.addCases_right] using geom.2.1 a (Fin.natAdd B.q b)
  have tm a b : dot (T a) (P.cov b).pk.val=0 := by
    simpa only [T,Fin.addCases_left] using geom.2.1 a (Fin.castAdd f b)
  have qw a b : dot (P.W0 a) (Q b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using EW a b)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right] using tw a b) b
  have qy a b : dot (Q a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (Q a) (y b)=0)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using EY a b)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using ty a b) a
  have qm i a : dot (Q a) (P.cov (J i)).pk.val=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) (P.cov (J i)).pk.val=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using EP (J i) (ji i) a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using tm a (J i)) a
  exact B.history_covers_full_span J Ji pick P sp y yl (by dsimp only;omega) L ag ai
    (fun i=>cd (J i) (ji i)) fd QI qw qy qm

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
