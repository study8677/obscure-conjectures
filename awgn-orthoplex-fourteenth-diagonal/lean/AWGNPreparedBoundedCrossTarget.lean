import AWGNPreparedTwoBlockRelativeScore

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum)
open AwgnFieldToolkit (le_of_lt)

theorem PreparedBlockCrossBudget.external_relative {m n d a : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K S : R} {A : Fin a→CentroidBlock m} {γ : Nat→Fin a→R}
    (B : PreparedBlockCrossBudget W Z o good s K S A γ) (D : CentroidBlock m)
    (dg : good D) (da : ∀ i,D≠A i) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (γ t)
    let Q := fun t=>orthogonalResidual (fun i=>W t (B.p i)) (B.hp t) (U t)
    RelativeScoreTail (fun t=>dot (U t) (Z t D)) (fun t=>dot (Q t) (Z t D)) K := by
  intro U Q
  exact ⟨fun t=>(B.ext t _ dg da).1,B.loss,fun _=>0,B.loss0,fun _=>AwgnFieldToolkit.le_refl,
    B.lossL,limit_const 0,fun t=>by rw [AwgnFieldToolkit.add_zero];exact (B.ext t _ dg da).2⟩

set_option maxHeartbeats 12500000 in
theorem two_prepared_bounded_cross_target {m n d a b f : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R) (K S : R)
    (sp : ∀ t,0<s t)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (ba : ∀ i j,B i≠A j) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (α : Nat→Fin a→R) (β : Nat→Fin b→R) (bp : ∀ t i,0≤β t i) (bm : ∀ t,finSum (β t)=1)
    (P : PreparedBlockCrossBudget W Z o good s K S A α)
    (Q : PreparedBlockCrossBudget W Z o good s K S B β)
    (x y : Fin d→R) (z : Fin f→Fin d→R) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let V := fun t=>coordinates (fun i=>Z t (B i)) (β t)
    let VP := fun t=>orthogonalResidual (fun i=>W t (P.p i)) (P.hp t) (U t)
    let VQ := fun t=>orthogonalResidual (fun i=>W t (Q.p i)) (Q.hp t) (V t)
    let M := fun t=>Fin.addCases (m:=2) (Fin.cases (U t) (fun _ : Fin 1=>V t)) (fun i=>Z t (F i))
    let N : Fin (2+f)→Fin d→R := Fin.addCases (m:=2) (Fin.cases x (fun _ : Fin 1=>y)) z
    (∀ j,RealConverges (fun t=>VP t j) (x j)) →
    (∀ j,RealConverges (fun t=>VQ t j) (y j)) →
    (∀ i j,RealConverges (fun t=>Z t (F i) j) (z i j)) →
    (∀ i j,i≠j→0≤dot (N i) (N j)) → HasTargetDotEdges (2+f) M := by
  intro U V VP VQ M N xl yl zl pos
  have uv : RealConverges (fun t=>dot (U t) (V t)) (dot x y) := relative_score_tail_limit
    (two_prepared_blocks_relative_score W Z o good s sp K S A B bg ba α β bp bm P Q)
    (limit_dot _ _ _ _ xl yl)
  have uf i : RealConverges (fun t=>dot (U t) (Z t (F i))) (dot x (z i)) :=
    relative_score_tail_limit (P.external_relative (F i) (fg i) (fa i)) (limit_dot _ _ _ _ xl (zl i))
  have vf i : RealConverges (fun t=>dot (V t) (Z t (F i))) (dot y (z i)) :=
    relative_score_tail_limit (Q.external_relative (F i) (fg i) (fb i)) (limit_dot _ _ _ _ yl (zl i))
  let C : Fin 2→Nat→Fin d→R := Fin.cases U (fun _=>V)
  let L : Fin 2→Fin d→R := Fin.cases x (fun _=>y)
  have ML t i : M t (Fin.castAdd f i)=C i t := by
    rw [show M t (Fin.castAdd f i)=Fin.cases (U t) (fun _ : Fin 1=>V t) i by exact Fin.addCases_left i]
    exact Fin.cases (motive:=fun i=>Fin.cases (U t) (fun _ : Fin 1=>V t) i=C i t) rfl (fun _=>rfl) i
  have NL i : N (Fin.castAdd f i)=L i := Fin.addCases_left i
  have MR t i : M t (Fin.natAdd 2 i)=Z t (F i) := Fin.addCases_right i
  have NR i : N (Fin.natAdd 2 i)=z i := Fin.addCases_right i
  have LR a i : RealConverges (fun t=>dot (C a t) (Z t (F i))) (dot (L a) (z i)) :=
    Fin.cases (motive:=fun a=>RealConverges (fun t=>dot (C a t) (Z t (F i))) (dot (L a) (z i)))
      (uf i) (fun _=>vf i) a
  have LL a b : a≠b→RealConverges (fun t=>dot (C a t) (C b t)) (dot (L a) (L b)) := by
    refine Fin.cases (motive:=fun a=>a≠b→RealConverges (fun t=>dot (C a t) (C b t)) (dot (L a) (L b))) ?_ ?_ a
    · exact Fin.cases (motive:=fun b=>(0:Fin 2)≠b→RealConverges (fun t=>dot (C 0 t) (C b t)) (dot (L 0) (L b)))
        (fun h=>False.elim (h rfl)) (fun _ _=>uv) b
    · intro a
      refine Fin.cases (motive:=fun b=>a.succ≠b→RealConverges (fun t=>dot (C a.succ t) (C b t)) (dot (L a.succ) (L b))) ?_ ?_ b
      · intro _
        change RealConverges (fun t=>dot (V t) (U t)) (dot y x)
        simpa only [dot_comm (V _) (U _),dot_comm y x] using uv
      · intro b h;exact False.elim (h (congrArg Fin.succ (Subsingleton.elim _ _)))
  let Rel := fun i j=>RealConverges (fun t=>dot (M t i) (M t j)) (dot (N i) (N j))
  have all i j : i≠j→Rel i j := by
    refine Fin.addCases (m:=2) (motive:=fun i=>i≠j→Rel i j) ?_ ?_ i
    · intro i
      refine Fin.addCases (m:=2) (motive:=fun j=>Fin.castAdd f i≠j→Rel (Fin.castAdd f i) j) ?_ ?_ j
      · intro j ne
        simpa only [Rel,ML,NL] using LL i j (fun e=>ne (congrArg (Fin.castAdd f) e))
      · intro j _
        simpa only [Rel,ML,MR,NL,NR] using LR i j
    · intro i
      refine Fin.addCases (m:=2) (motive:=fun j=>Fin.natAdd 2 i≠j→Rel (Fin.natAdd 2 i) j) ?_ ?_ j
      · intro j _
        simp only [Rel,ML,MR,NL,NR,dot_comm (Z _ (F i)) (C j _),dot_comm (z i) (L j)]
        exact LR j i
      · intro j _
        simpa only [Rel,MR,NR] using limit_dot _ _ _ _ (zl i) (zl j)
  have H := target_dot_edges_of_compression M (fun _ (_ : Fin 0)=>0) (fun e=>dot (N e.1) (N e.2)) all
    (fun i j ne=>by rw [show dot (fun _ : Fin 0=>(0:R)) (fun _=>0)=0 from AwgnFieldProjection.finSum_zero_size _];exact pos i j ne)
  simpa only [Nat.sub_zero] using H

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
