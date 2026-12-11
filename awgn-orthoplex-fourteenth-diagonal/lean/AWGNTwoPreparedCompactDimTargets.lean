import AWGNTwoCompactRowsDimDispatch
import AWGNPreparedBoundedCrossTarget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 21000000 in
theorem two_prepared_compact_dim_targets {m n d e a b f k : Nat}
    (sz : e+k=d) (Head : Fin e→Fin d→R) (Hi : CoordinateIndependent Head)
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R) (K S : R)
    (sp : ∀ t,0<s t)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (ba : ∀ i j,B i≠A j) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (α : Nat→Fin a→R) (β : Nat→Fin b→R) (bp : ∀ t i,0≤β t i) (bm : ∀ t,finSum (β t)=1)
    (P : PreparedBlockCrossBudget W Z o good s K S A α)
    (Q : PreparedBlockCrossBudget W Z o good s K S B β)
    (x y : Fin d→R) (z : Fin f→Fin d→R) (Ω Ξ : R)
    (xn : ∀ i,dot (Head i) x=0) (yn : ∀ i,dot (Head i) y=0) (zn : ∀ i j,dot (Head i) (z j)=0)
    (xN : Ω+coordSize x=1) (yN : Ξ+coordSize y=1)
    (cap : ∀ t i j,i≠j→dot (Z t (F i)) (Z t (F j))≤K) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let V := fun t=>coordinates (fun i=>Z t (B i)) (β t)
    let VP := fun t=>orthogonalResidual (fun i=>W t (P.p i)) (P.hp t) (U t)
    let VQ := fun t=>orthogonalResidual (fun i=>W t (Q.p i)) (Q.hp t) (V t)
    let p := fun t=>compactSiteWeight (fun _ : Fin 1=>VP t) 0
    let q := fun t=>compactSiteWeight (fun _ : Fin 1=>VQ t) 0
    RealConverges p Ω → RealConverges q Ξ →
    (∀ j,RealConverges (fun t=>p t*VP t j) (x j)) →
    (∀ j,RealConverges (fun t=>q t*VQ t j) (y j)) →
    (∀ i j,RealConverges (fun t=>Z t (F i) j) (z i j)) →
    HasTargetDotEdges (2+f-k) (fun t=>Fin.addCases (m:=2)
      (Fin.cases (U t) (fun _ : Fin 1=>V t)) (fun i=>Z t (F i))) ∨ (Ω=0 ∧ Ξ=0 ∧ ¬CoordinateIndependent (Fin.cases x (fun _ : Fin 1=>y))) := by
  intro U V VP VQ p q pl ql xl yl zl
  let M : Nat→Fin (2+f)→Fin d→R := fun t=>Fin.addCases (m:=2) (Fin.cases (U t) (fun _ : Fin 1=>V t)) (fun i=>Z t (F i))
  let N : Nat→Fin (2+f)→Fin d→R := fun t=>Fin.addCases (m:=2) (Fin.cases (VP t) (fun _ : Fin 1=>VQ t)) (fun i=>Z t (F i))
  let L : Fin (2+f)→Fin d→R := Fin.addCases (m:=2) (Fin.cases x (fun _ : Fin 1=>y)) z
  let wt : Nat→Fin (2+f)→R := fun t=>Fin.addCases (m:=2) (Fin.cases (p t) (fun _ : Fin 1=>q t)) (fun _=>1)
  let ws : Fin (2+f)→R := Fin.addCases (m:=2) (Fin.cases Ω (fun _ : Fin 1=>Ξ)) (fun _=>1)
  let i₀ := Fin.castAdd f (0:Fin 2)
  let i₁ := Fin.castAdd f (1:Fin 2)
  have j₀ : i₀=0 := Fin.ext rfl
  have j₁ : i₁=1 := Fin.ext (by
    change 1=1%(2+f)
    rw [Nat.mod_eq_of_lt (by omega)])
  have casesF (i : Fin (2+f)) : i=i₀ ∨ i=i₁ ∨ ∃ j : Fin f,i=Fin.natAdd 2 j := by
    refine Fin.addCases (motive:=fun i=>i=i₀ ∨ i=i₁ ∨ ∃ j : Fin f,i=Fin.natAdd 2 j) ?_ ?_ i
    · exact Fin.cases (motive:=fun i=>Fin.castAdd f i=i₀ ∨ Fin.castAdd f i=i₁ ∨ ∃ j : Fin f,Fin.castAdd f i=Fin.natAdd 2 j)
        (Or.inl rfl) (fun j=>Or.inr (Or.inl (congrArg (Fin.castAdd f) (congrArg Fin.succ (Subsingleton.elim j 0)))))
    · exact fun j=>Or.inr (Or.inr ⟨j,rfl⟩)
  have wp t i : 0≤wt t i := by
    rcases casesF i with rfl|rfl|⟨i,rfl⟩
    · simpa only [wt,i₀,Fin.addCases_left,Fin.cases_zero] using le_of_lt (compact_weight_positive (fun _ : Fin 1=>VP t) 0)
    · simpa only [wt,i₁,Fin.addCases_left,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using
        le_of_lt (compact_weight_positive (fun _ : Fin 1=>VQ t) 0)
    · simp only [wt,Fin.addCases_right]; grind only
  have wL i : RealConverges (fun t=>wt t i) (ws i) := by
    rcases casesF i with rfl|rfl|⟨i,rfl⟩
    · exact pl
    · exact ql
    · simpa only [wt,ws,Fin.addCases_right] using limit_const (1:R)
  have wL0 i : 0≤ws i := limit_preserves_le _ _ _ _ (limit_const 0) (wL i) ⟨0,fun t _=>wp t i⟩
  have ls i j : RealConverges (fun t=>wt t i*N t i j) (L i j) := by
    rcases casesF i with rfl|rfl|⟨i,rfl⟩
    · exact xl j
    · exact yl j
    · simpa only [wt,N,L,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using zl i j
  have ln i j : dot (Head i) (L j)=0 := by
    rcases casesF j with rfl|rfl|⟨j,rfl⟩
    · exact xn i
    · exact yn i
    · simpa only [L,Fin.addCases_right] using zn i j
  have nn i (iz : ws i=0) : ∃ j,L i j≠0 := by
    rcases casesF i with rfl|rfl|⟨i,rfl⟩
    · change Ω=0 at iz
      change ∃ j,x j≠0
      apply Classical.byContradiction
      intro h
      have E : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun q=>h ⟨j,q⟩))
      rw [E,iz] at xN
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at xN
      grind only
    · change Ξ=0 at iz
      change ∃ j,y j≠0
      apply Classical.byContradiction
      intro h
      have E : y=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun q=>h ⟨j,q⟩))
      rw [E,iz] at yN
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at yN
      grind only
    · have H : (1:R)=0 := by simpa only [ws,Fin.addCases_right] using iz
      grind only
  have LR i j (ne : i≠j) : RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (N t i) (N t j)) K := by
    rcases casesF i with rfl|rfl|⟨i,rfl⟩ <;> rcases casesF j with rfl|rfl|⟨j,rfl⟩
    · exact False.elim (ne rfl)
    · exact two_prepared_blocks_relative_score W Z o good s sp K S A B bg ba α β bp bm P Q
    · simpa only [M,N,i₀,Fin.addCases_left,Fin.addCases_right,Fin.cases_zero] using P.external_relative _ (fg j) (fa j)
    · exact relative_score_tail_swap_dot _ _ _ _ K (two_prepared_blocks_relative_score W Z o good s sp K S A B bg ba α β bp bm P Q)
    · exact False.elim (ne rfl)
    · simpa only [M,N,i₁,Fin.addCases_left,Fin.addCases_right,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using Q.external_relative _ (fg j) (fb j)
    · simpa only [M,N,i₀,Fin.addCases_left,Fin.addCases_right,Fin.cases_zero] using relative_score_tail_swap_dot _ _ _ _ K (P.external_relative _ (fg i) (fa i))
    · simpa only [M,N,i₁,Fin.addCases_left,Fin.addCases_right,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using relative_score_tail_swap_dot _ _ _ _ K (Q.external_relative _ (fg i) (fb i))
    · simp only [M,N,Fin.addCases_right]
      exact ⟨fun t=>cap t i j (fun h=>ne (congrArg (Fin.natAdd 2) h)),
        (fun _=>0),(fun _=>0),(fun _=>AwgnFieldToolkit.le_refl),(fun _=>AwgnFieldToolkit.le_refl),
        limit_const 0,limit_const 0,(fun t=>by unfold realAbs;split <;> grind only)⟩
  rcases two_compact_rows_dim_dispatch_complete sz Head Hi M N L wt ws K wp wL0 wL ls ln LR nn
    (fun i=>by simp only [ws,Fin.addCases_right];grind only) with E|⟨E,F,H⟩
  · exact Or.inl E
  · exact Or.inr ⟨by rw [←j₀] at E; exact E,by rw [←j₁] at F;exact F,by
      intro indep
      apply H
      have eq : (fun i : Fin 2=>L (Fin.castAdd f i))=Fin.cases x (fun _ : Fin 1=>y) := by
        funext i
        exact Fin.addCases_left _
      rwa [eq]⟩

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
