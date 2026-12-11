import AWGNFourteenthThreeTailNormalFrame
import AWGNPreparedFamilyRelativeScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.three_tail_guard_initial_compact {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (ha : B.a=3)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let F := Fin.addCases (motive:=fun _=>CentroidBlock m) B.D B.F
    let p := fun i=>(P.cov i).pk
    let U := fun t i=>coordinates (fun a=>Z t (B.A i a)) ((p i).α t)
    let Q := fun t i=>orthogonalResidual (fun a=>P.W t ((p i).p a)) ((p i).h t) (U t i)
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun i=>(p i).val) (Fin.addCases (fun i=>v (B.D i)) y)
    let g : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun i=>(p i).weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    let Raw : Nat→Fin (B.q+(B.b+f))→Fin (n+7)→R := fun t=>Fin.addCases (U t) (fun a=>Z t (F a))
    let Pr : Nat→Fin (B.q+(B.b+f))→Fin (n+7)→R := fun t=>Fin.addCases (Q t) (fun a=>Z t (F a))
    HasTargetDotEdges (B.q+(B.b+f)-4) Raw ∨
      ∃ (a : Nat) (I : Fin (a+1)→Fin (B.q+(B.b+f))) (c : Fin (a+1)→R),
        1≤a ∧ a≤4 ∧ Function.Injective I ∧ (∀ i,g (I i)=0) ∧
        (∀ i,0<c i) ∧ coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
        (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
        (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) ∧
        (a=4→∀ j,(∀ i,I i≠j)→0<g j ∧ V j=(fun _=>0) ∧ ∀ k,RealConverges (fun t=>Pr t j k) 0) := by
  intro F p U Q V g Raw Pr
  classical
  let good := fun D=>D∈base
  obtain ⟨G,Gi,Gp,Gd,Gy⟩ := B.three_tail_normal_frame ha P y yl
  have fg a : good (F a) := Fin.addCases (motive:=fun a=>good (F a))
    (fun a=>by simpa only [F,Fin.addCases_left] using B.dm a)
    (fun a=>by simpa only [F,Fin.addCases_right] using B.fm a) a
  have fi : Function.Injective F := fin_join_injective_disjoint _ _ B.di B.fi B.df
  have fa a j : ∀ u,F a≠B.A j u := Fin.addCases (motive:=fun a=>∀ u,F a≠B.A j u)
    (fun a u=>by simpa only [F,Fin.addCases_left] using B.da a j u)
    (fun a u=>by simpa only [F,Fin.addCases_right] using B.fa a j u) a
  have rel a b (ne : a≠b) : RelativeScoreTail (fun t=>dot (Raw t a) (Raw t b)) (fun t=>dot (Pr t a) (Pr t b)) K := by
    exact prepared_block_family_relative_scores (fun i=>B.k i+1) P.W Z P.o good s K P.S sp B.A B.am B.dis
      (fun t i=>(p i).α t) (fun t i j=>le_of_lt ((p i).ap t j)) (fun t i=>(p i).am t)
      (fun i=>(p i).asPrepared sp) F fg fa
      (fun t i j ne=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fg i) (fg j) (fun e=>ne (fi e))) a b ne
  have vn u a : dot (G a) (V u)=0 :=
    Fin.addCases (motive:=fun u=>dot (G a) (V u)=0) (fun u=>by simpa only [V,Fin.addCases_left] using Gp a u)
      (fun u=>Fin.addCases (motive:=fun u=>dot (G a) (V (Fin.natAdd B.q u))=0)
        (fun u=>by simpa only [V,Fin.addCases_right,Fin.addCases_left] using Gd a u)
        (fun u=>by simpa only [V,Fin.addCases_right] using Gy a u) u) u
  let qw t i := compactSiteWeight (fun _ : Fin 1=>Q t i) 0
  let dw t i := compactSiteWeight (fun _ : Fin 1=>Z t (B.D i)) 0
  let wt : Nat→Fin (B.q+(B.b+f))→R := fun t=>Fin.addCases (qw t) (Fin.addCases (dw t) (fun _ : Fin f=>1))
  have wp t u : 0<wt t u := Fin.addCases (motive:=fun u=>0<wt t u)
    (fun u=>by simpa only [wt,Fin.addCases_left] using compact_weight_positive (fun _ : Fin 1=>Q t u) 0)
    (fun u=>Fin.addCases (motive:=fun u=>0<wt t (Fin.natAdd B.q u))
      (fun u=>by simpa only [wt,Fin.addCases_right,Fin.addCases_left] using compact_weight_positive (fun _ : Fin 1=>Z t (B.D u)) 0)
      (fun _=>by simp only [wt,Fin.addCases_right];grind only) u) u
  have dn (d : Fin B.b) : ∃ a,v (B.D d) a≠0 := by
    apply Classical.byContradiction
    intro no
    let c : Fin B.b→R := fun a=>if a=d then 1 else 0
    have w a : v (B.D d) a=0 := Classical.byContradiction (fun e=>no ⟨a,e⟩)
    have zz a : coordinates (fun a=>v (B.D a)) c a=0 := by
      change AwgnFieldProjection.finSum (fun j=>c j*v (B.D j) a)=0
      have eq : (fun j=>c j*v (B.D j) a)=(fun _=>0) := by
        funext j
        by_cases h : j=d
        · subst j;rw [w,AwgnFieldToolkit.mul_zero]
        · simp only [c,h,ite_false,AwgnFieldToolkit.zero_mul]
      rw [eq,AwgnFieldProjection.finSum_zero]
    have impossible := B.dd c zz d
    simp only [c,ite_true] at impossible
    grind only
  have nz u : g u=0→∃ j,V u j≠0 := Fin.addCases (motive:=fun u=>g u=0→∃ j,V u j≠0)
    (fun (u : Fin B.q) h=>by
      have hu : (p u).weight=0 := by simpa only [g,Fin.addCases_left] using h
      simpa only [V,Fin.addCases_left] using physical_covering_val_nonzero_of_weight_zero (p u) hu)
    (fun u=>Fin.addCases (motive:=fun u=>g (Fin.natAdd B.q u)=0→∃ j,V (Fin.natAdd B.q u) j≠0)
      (fun u _=>by simpa only [V,Fin.addCases_right,Fin.addCases_left] using dn u)
      (fun u h=>by simp only [g,Fin.addCases_right] at h;grind only) u) u
  have wl u : RealConverges (fun t=>wt t u) (g u) := Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t u) (g u))
    (fun u=>by simpa only [wt,g,Fin.addCases_left,qw,Q,U,id] using (p u).weightL)
    (fun u=>Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.natAdd B.q u)) (g (Fin.natAdd B.q u)))
      (fun u=>by simpa only [wt,g,Fin.addCases_right,Fin.addCases_left,dw,B.dz] using P.iw _ (B.dm u))
      (fun _=>by simpa only [wt,g,Fin.addCases_right] using limit_const (1:R)) u) u
  have vl u a : RealConverges (fun t=>wt t u*Pr t u a) (V u a) :=
    Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t u*Pr t u a) (V u a))
      (fun u=>by simpa only [wt,Pr,V,Fin.addCases_left,qw,Q,U,id] using (p u).valL a)
      (fun u=>Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.natAdd B.q u)*Pr t (Fin.natAdd B.q u) a) (V (Fin.natAdd B.q u) a))
        (fun u=>by simpa only [wt,Pr,V,F,Fin.addCases_right,Fin.addCases_left,dw] using P.iv _ (B.dm u) a)
        (fun u=>by simpa only [wt,Pr,V,F,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using yl u a) u) u
  exact compact_normal_dimension_no_guards (n:=n+3) (d:=4) G Gi Raw Pr K wt g V vn wp nz wl vl rel

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
