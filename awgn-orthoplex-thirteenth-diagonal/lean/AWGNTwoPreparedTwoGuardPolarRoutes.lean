import AWGNTwoPolarSupportsFiveSixResidual
import AWGNTwoCompactRowsDimDispatch
import AWGNPreparedBoundedCrossTarget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 21000000 in
theorem two_prepared_two_guard_polar_routes {m n d a b f : Nat}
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
    (D : Fin 2→Fin d→R) (DI : CoordinateIndependent D) (dp : ∀ i,0<dot (D i) (D i))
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
    let M := fun t=>Fin.addCases (m:=2) (Fin.cases (U t) (fun _ : Fin 1=>V t)) (fun i=>Z t (F i))
    let L : Fin (2+f)→Fin d→R := Fin.addCases (m:=2) (Fin.cases x (fun _ : Fin 1=>y)) z
    let ws : Fin (2+f)→R := Fin.addCases (m:=2) (Fin.cases Ω (fun _ : Fin 1=>Ξ)) (fun _=>1)
    (∀ i j,dot (D j) (L i)≤0) →
    (∀ i,∃ c : Fin 2→R,(∀ j,0≤c j) ∧ L i=(fun j=> -(coordinates D c j)) ∧
      (∀ j k,c j=0→0<c k→dot (D j) (D k)=0)) →
    HasTargetDotEdges (2+f) M ∨
    ∃ c : Fin (2+f)→Fin 2→R,(∀ i j,0≤c i j) ∧ (∀ i,L i=(fun j=> -(coordinates D (c i) j))) ∧
      (∀ i a b,c i a=0→0<c i b→dot (D a) (D b)=0) ∧ (∀ i,ws i=0→∃ a,0<c i a) ∧
      ((∃ b,ws b=0 ∧ (∀ j,j≠b→0<ws j) ∧ (∀ j,j≠b→∀ a,0<c b a→dot (D a) (L j)=0)) ∨
        ∃ b e,b≠e ∧ ws b=0 ∧ ws e=0 ∧ dot (D 0) (D 1)=0 ∧
          (∀ a,0<c b a→c e a=0) ∧ (∀ i,i≠b→i≠e→0<ws i ∧ L i=(fun _=>0))) := by
  classical
  intro U V VP VQ p q pl ql xl yl zl M L ws pol family
  let N : Nat→Fin (2+f)→Fin d→R := fun t=>Fin.addCases (m:=2) (Fin.cases (VP t) (fun _ : Fin 1=>VQ t)) (fun i=>Z t (F i))
  let wt : Nat→Fin (2+f)→R := fun t=>Fin.addCases (m:=2) (Fin.cases (p t) (fun _ : Fin 1=>q t)) (fun _=>1)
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
  have wp t i : 0<wt t i := by
    rcases casesF i with rfl|rfl|⟨i,rfl⟩
    · simpa only [wt,i₀,Fin.addCases_left,Fin.cases_zero] using compact_weight_positive (fun _ : Fin 1=>VP t) 0
    · simpa only [wt,i₁,Fin.addCases_left,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using
        compact_weight_positive (fun _ : Fin 1=>VQ t) 0
    · simp only [wt,Fin.addCases_right]; grind only
  have wL i : RealConverges (fun t=>wt t i) (ws i) := by
    rcases casesF i with rfl|rfl|⟨i,rfl⟩
    · exact pl
    · exact ql
    · simpa only [wt,ws,Fin.addCases_right] using limit_const (1:R)
  have wL0 i : 0≤ws i := limit_preserves_le _ _ _ _ (limit_const 0) (wL i) ⟨0,fun t _=>le_of_lt (wp t i)⟩
  have ls i j : RealConverges (fun t=>wt t i*N t i j) (L i j) := by
    rcases casesF i with rfl|rfl|⟨i,rfl⟩
    · exact xl j
    · exact yl j
    · simpa only [wt,N,L,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using zl i j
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
  let c := fun i=>Classical.choose (family i)
  have cb i := Classical.choose_spec (family i)
  have cp i (zero : ws i=0) : ∃ a,0<c i a := by
    apply Classical.byContradiction
    intro no
    have eq : c i=(fun _=>0) := funext (fun a=>by
      have p := (cb i).1 a
      have n : ¬0<c i a := fun h=>no ⟨a,h⟩
      grind only)
    obtain ⟨j,ne⟩ := nn i zero
    apply ne
    rw [(cb i).2.1]
    change -(coordinates D (c i) j)=0
    rw [eq]
    simp [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
    grind only
  rcases compact_two_polar_family_routesSixResidual M N K wt ws L D DI dp c
    (fun i=>(cb i).1) (fun i=>(cb i).2.1) (fun i=>(cb i).2.2) cp pol wp wL0 wL ls LR with ⟨_,ed⟩|other
  · left
    let ix := List.finRange (2+f)
    let pairs := withinList ix
    have ne e (em : e∈pairs) : e.1≠e.2 := (within_pair_mem ix e em).2.2 (List.nodup_finRange _)
    let r : Fin (2+f)×Fin (2+f)→R := fun e=>if h : e.1≠e.2 then Classical.choose (ed _ _ h) else 0
    have lim e (em : e∈pairs) : RealConverges (fun t=>dot (M t e.1) (M t e.2)) (r e) := by
      simpa only [r,dite_eq_left (ne e em)] using (Classical.choose_spec (ed _ _ (ne e em))).2
    have nonneg : 0≤realListSum pairs r := PlanarAux.planar_fold_nonneg pairs _ (fun e em=>by
      simpa only [r,dite_eq_left (ne e em)] using (Classical.choose_spec (ed _ _ (ne e em))).1)
    have count : (2+f)*(2+f-1)≤2*pairs.length := by
      have E := within_list_count ix
      have H : ix.length=2+f := by simp [ix]
      rw [H] at E
      change (2+f)*(2+f-1)≤2*(withinList ix).length
      simpa only [Nat.mul_sub,Nat.mul_one] using (show (2+f)*(2+f)-(2+f)≤2*(withinList ix).length by omega)
    exact ⟨pairs,count,within_oriented_unique ix (List.nodup_finRange _),ne,r,lim,nonneg⟩
  · exact Or.inr ⟨c,fun i=>(cb i).1,fun i=>(cb i).2.1,fun i=>(cb i).2.2,cp,other⟩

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
