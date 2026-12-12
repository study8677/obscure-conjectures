import AWGNThreePreparedCompactPlaneWithGuard
import AWGNTwelfthTwoMacroTwoGuardTetradDispatch
import AWGNPreparedFamilyRelativeScores
import AWGNSimplexRegularFirstHistoryFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def ThreeGuardPlaneCircuit {d : Nat} (C : Fin 3→Fin d→R) (g : Fin 3→R)
    {f : Nat} (y : Fin f→Fin d→R) : Prop :=
  (∃ i j : Fin 3,i≠j ∧ g i=0 ∧ g j=0 ∧ ∃ c : R,0<c ∧ (∀ u,C i u+c*C j u=0) ∧
    (∀ q,q≠i→q≠j→dot (C i) (C q)=0 ∧ dot (C j) (C q)=0) ∧
    (∀ q : Fin f,dot (C i) (y q)=0 ∧ dot (C j) (y q)=0)) ∨
  ((∀ i,g i=0) ∧
    (∃ c : Fin 3→R,(∀ i,0<c i) ∧ coordinates C c=(fun _=>0) ∧
      CoordinateIndependent (fun i : Fin 2=>C i.succ)) ∧
    ∀ i j,dot (C i) (y j)=0)

set_option maxHeartbeats 22000000 in
theorem history_retained_guard_plane_routes {m n a b e f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) (PA : HistoricalCompactOn L W0 ω v σ)
    {B : Fin b→CentroidBlock m} (P : SimplexCompactCovering W W0 Z o (fun D=>D∈base) B s K S v id)
    (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base)
    (dis : ∀ i j,A i≠B j) (sp : ∀ t,0<s t)
    (D : CentroidBlock m) (dg : D∈base) (da : ∀ i,D≠A i) (db : ∀ i,D≠B i)
    (dz : ω D=0) (dn : ∃ j,v D j≠0)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (df : ∀ i,D≠F i)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (N : Fin (n+5)→Fin (n+7)→R) (Ni : CoordinateIndependent N)
    (ha : ∀ j,dot (N j) PA.val=0) (hp : ∀ j,dot (N j) P.val=0)
    (hd : ∀ j,dot (N j) (v D)=0) (hy : ∀ j k,dot (N j) (y k)=0) :
    let τ := fun t=>L.σ (σ t)
    let XX := fun t=>coordinates (fun i=>Z (τ t) (A i)) (L.θ (σ t))
    let YY := fun t=>coordinates (fun i=>Z (τ t) (B i)) (P.α (τ t))
    let raw : Nat→Fin (3+f)→Fin (n+7)→R := fun t=>Fin.addCases
      (motive:=fun _=>Fin (n+7)→R)
      (Fin.cases (XX t) (Fin.cases (YY t) (fun _ : Fin 1=>Z (τ t) D)))
      (fun i=>Z (τ t) (F i))
    HasTargetDotEdges (f+1) raw ∨
    ThreeGuardPlaneCircuit (Fin.cases PA.val (Fin.cases P.val (fun _ : Fin 1=>v D)))
      (Fin.cases PA.weight (Fin.cases P.weight (fun _ : Fin 1=>(0:R)))) y := by
  intro τ XX YY raw
  classical
  let C : Fin 3→Fin (n+7)→R := Fin.cases (motive:=fun _=>Fin (n+7)→R) PA.val (Fin.cases P.val (fun _ : Fin 1=>v D))
  let g₀ : Fin 3→R := Fin.cases PA.weight (Fin.cases P.weight (fun _ : Fin 1=>(0:R)))
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let tail := fun (x : Nat→R) (r : R) (h : RealConverges x r)=>limit_along_strict_steps x r h τ ts
  let W' := fun t=>W (τ t)
  let Z' := fun t=>Z (τ t)
  let s' := fun t=>s (τ t)
  let good := fun D=>D∈base
  let B' := P.rebase τ ts
  let PB := B'.asPrepared (fun t=>sp (τ t))
  let X := fun t=>orthogonalResidual (fun i=>W' t (PA.block.p i)) (PA.block.hp t) (XX t)
  let Y := fun t=>orthogonalResidual (fun i=>W' t (PB.p i)) (PB.hp t) (YY t)
  let ZD := fun t=>Z' t D
  let Proj : Nat→Fin (3+f)→Fin (n+7)→R := fun t=>Fin.addCases (motive:=fun _=>Fin (n+7)→R)
    (Fin.cases (X t) (Fin.cases (Y t) (fun _ : Fin 1=>ZD t))) (fun j=>Z' t (F j))
  let V : Fin (3+f)→Fin (n+7)→R := Fin.addCases (motive:=fun _=>Fin (n+7)→R) C y
  let g : Fin (3+f)→R := Fin.addCases g₀ (fun _ : Fin f=>1)
  let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>X t) 0
  let ν := fun t=>compactSiteWeight (fun _ : Fin 1=>Y t) 0
  let η := fun t=>compactSiteWeight (fun _ : Fin 1=>ZD t) 0
  let w : Nat→Fin (3+f)→R := fun t=>Fin.addCases
    (Fin.cases (κ t) (Fin.cases (ν t) (fun _ : Fin 1=>η t))) (fun _ : Fin f=>1)
  have oV i j : dot (N j) (V i)=0 :=
    Fin.addCases (motive:=fun i=>dot (N j) (V i)=0)
      (fun i=>Fin.cases (motive:=fun i=>dot (N j) (V (Fin.castAdd f i))=0)
        (by simpa only [V,C,Fin.addCases_left,Fin.cases_zero] using ha j)
        (fun i=>Fin.cases (motive:=fun i=>dot (N j) (V (Fin.castAdd f i.succ))=0)
          (by simpa only [V,C,Fin.addCases_left,Fin.cases_succ,Fin.cases_zero] using hp j)
          (fun i=>by simpa only [V,C,Fin.addCases_left,Fin.cases_succ] using hd j) i) i)
      (fun i=>by simpa only [V,Fin.addCases_right] using hy j i) i
  have wp t i : 0<w t i :=
    Fin.addCases (motive:=fun i=>0<w t i)
      (fun i=>Fin.cases (motive:=fun i=>0<w t (Fin.castAdd f i))
        (by simpa only [w,Fin.addCases_left,Fin.cases_zero] using compact_weight_positive (fun _ : Fin 1=>X t) 0)
        (fun i=>Fin.cases (motive:=fun i=>0<w t (Fin.castAdd f i.succ))
          (by simpa only [w,Fin.addCases_left,Fin.cases_succ,Fin.cases_zero] using compact_weight_positive (fun _ : Fin 1=>Y t) 0)
          (fun _=>by simpa only [w,Fin.addCases_left,Fin.cases_succ] using compact_weight_positive (fun _ : Fin 1=>ZD t) 0) i) i)
      (fun _=>by simp only [w,Fin.addCases_right];grind only) i
  have nz i : g i=0→∃ j,V i j≠0 :=
    Fin.addCases (motive:=fun i=>g i=0→∃ j,V i j≠0)
      (fun i=>Fin.cases (motive:=fun i=>g (Fin.castAdd f i)=0→∃ j,V (Fin.castAdd f i) j≠0)
        (fun h=>by
          have h0 : PA.weight=0 := by simpa only [g,g₀,Fin.addCases_left,Fin.cases_zero] using h
          have hn : ∃ j,PA.val j≠0 := by
            apply Classical.byContradiction
            intro no
            have z : PA.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>no ⟨j,e⟩))
            have m := PA.mass
            rw [h0,z] at m
            simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
            grind only
          simpa only [V,C,Fin.addCases_left,Fin.cases_zero] using hn)
        (fun i=>Fin.cases (motive:=fun i=>g (Fin.castAdd f i.succ)=0→∃ j,V (Fin.castAdd f i.succ) j≠0)
          (fun h=>by
            have h0 : P.weight=0 := by simpa only [g,g₀,Fin.addCases_left,Fin.cases_succ,Fin.cases_zero] using h
            simpa only [V,C,Fin.addCases_left,Fin.cases_succ,Fin.cases_zero] using physical_covering_val_nonzero_of_weight_zero P h0)
          (fun _ _=>by simpa only [V,C,Fin.addCases_left,Fin.cases_succ] using dn) i) i)
      (fun _ h=>by simp only [g,Fin.addCases_right] at h;grind only) i
  have wl i : RealConverges (fun t=>w t i) (g i) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>w t i) (g i))
      (fun i=>Fin.cases (motive:=fun i=>RealConverges (fun t=>w t (Fin.castAdd f i)) (g (Fin.castAdd f i)))
        (by simpa only [w,g,g₀,κ,X,W',XX,Fin.addCases_left,Fin.cases_zero] using PA.limW)
        (fun i=>Fin.cases (motive:=fun i=>RealConverges (fun t=>w t (Fin.castAdd f i.succ)) (g (Fin.castAdd f i.succ)))
          (by simpa only [w,g,g₀,ν,Y,W',PB,B',SimplexCompactCovering.rebase,SimplexCompactCovering.asPrepared,YY,id,Fin.addCases_left,Fin.cases_succ,Fin.cases_zero] using B'.weightL)
          (fun _=>by simpa only [w,g,g₀,η,ZD,Z',Fin.addCases_left,Fin.cases_succ,dz] using tail _ _ (iw D dg)) i) i)
      (fun _=>by simpa only [w,g,Fin.addCases_right] using limit_const (1:R)) i
  have vl i j : RealConverges (fun t=>w t i*Proj t i j) (V i j) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>w t i*Proj t i j) (V i j))
      (fun i=>Fin.cases (motive:=fun i=>RealConverges (fun t=>w t (Fin.castAdd f i)*Proj t (Fin.castAdd f i) j) (V (Fin.castAdd f i) j))
        (by simpa only [w,Proj,V,C,κ,X,W',XX,Fin.addCases_left,Fin.cases_zero] using PA.limV j)
        (fun i=>Fin.cases (motive:=fun i=>RealConverges (fun t=>w t (Fin.castAdd f i.succ)*Proj t (Fin.castAdd f i.succ) j) (V (Fin.castAdd f i.succ) j))
          (by simpa only [w,Proj,V,C,ν,Y,W',PB,B',SimplexCompactCovering.rebase,SimplexCompactCovering.asPrepared,YY,id,Fin.addCases_left,Fin.cases_succ,Fin.cases_zero] using B'.valL j)
          (fun _=>by simpa only [w,Proj,V,C,η,ZD,Z',Fin.addCases_left,Fin.cases_succ] using tail _ _ (iv D dg j)) i) i)
      (fun i=>by simpa only [w,Proj,V,Z',Fin.addCases_right,Lean.Grind.Semiring.one_mul] using tail _ _ (yl i j)) i
  let ar : Fin 2→Nat := Fin.cases a (fun _ : Fin 1=>b)
  let A' : (k : Fin 2)→Fin (ar k)→CentroidBlock m := Fin.cases (motive:=fun k=>Fin (ar k)→CentroidBlock m) A (fun _=>B)
  let α : Nat→(k : Fin 2)→Fin (ar k)→R := fun t=>Fin.cases (motive:=fun k=>Fin (ar k)→R)
    (L.θ (σ t)) (fun _=>B'.α t)
  let pp : ∀ k,PreparedBlockCrossBudget W' Z' o good s' K S (A' k) (fun t=>α t k) :=
    Fin.cases (motive:=fun k=>PreparedBlockCrossBudget W' Z' o good s' K S (A' k) (fun t=>α t k)) PA.block (fun _=>PB)
  let F' : Fin (1+f)→CentroidBlock m := Fin.addCases (motive:=fun _=>CentroidBlock m) (fun _ : Fin 1=>D) F
  have allg k : ∀ j,good (A' k j) := Fin.cases (motive:=fun k=>∀ j,good (A' k j)) ag (fun _=>bg) k
  have allp t k : ∀ j,0≤α t k j := Fin.cases (motive:=fun k=>∀ j,0≤α t k j)
    (fun j=>le_of_lt (L.tp (σ t) j)) (fun _ j=>le_of_lt (B'.ap t j)) k
  have allm t k : finSum (α t k)=1 := Fin.cases (motive:=fun k=>finSum (α t k)=1)
    (L.tm (σ t)) (fun _=>B'.am t) k
  have sep k l : k≠l→∀ i j,A' k i≠A' l j := by
    refine Fin.cases (motive:=fun k=>k≠l→∀ i j,A' k i≠A' l j) ?_ ?_ k
    · exact Fin.cases (motive:=fun l=>0≠l→∀ i j,A' 0 i≠A' l j)
        (fun e=>(e rfl).elim) (fun _ _=>dis) l
    · intro k
      refine Fin.cases (motive:=fun l=>k.succ≠l→∀ i j,A' k.succ i≠A' l j) ?_ ?_ l
      · exact fun _ i j=>Ne.symm (dis j i)
      · intro l ne
        have eq : k=l := Fin.ext (by have p:=k.isLt;have q:=l.isLt;omega)
        exact (ne (congrArg Fin.succ eq)).elim
  have mem j : good (F' j) :=
    Fin.addCases (motive:=fun j=>good (F' j))
      (fun j=>by simpa only [F',Fin.addCases_left] using dg)
      (fun j=>by simpa only [F',Fin.addCases_right] using fg j) j
  have fsep j k : ∀ i,F' j≠A' k i := by
    refine Fin.cases (motive:=fun k=>∀ i,F' j≠A' k i) ?_ ?_ k
    · intro i
      exact Fin.addCases (motive:=fun j=>F' j≠A i)
        (fun j=>by simpa only [F',Fin.addCases_left] using da i)
        (fun j=>by simpa only [F',Fin.addCases_right] using fa j i) j
    · intro _ i
      exact Fin.addCases (motive:=fun j=>F' j≠B i)
        (fun j=>by simpa only [F',Fin.addCases_left] using db i)
        (fun j=>by simpa only [F',Fin.addCases_right] using fb j i) j
  have F'i : Function.Injective F' :=
    fin_join_injective_disjoint _ _ (fun i j _=>Fin.ext (by have a:=i.isLt;have b:=j.isLt;omega)) fi (fun _ j=>df j)
  have caps t i j (ne : i≠j) : dot (Z' t (F' i)) (Z' t (F' j))≤K :=
    fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (mem i) (mem j) (fun e=>ne (F'i e))
  let raw' : Nat→Fin (2+(1+f))→Fin (n+7)→R := fun t=>Fin.addCases (motive:=fun _=>Fin (n+7)→R)
    (fun k=>coordinates (fun j=>Z' t (A' k j)) (α t k)) (fun j=>Z' t (F' j))
  let proj' : Nat→Fin (2+(1+f))→Fin (n+7)→R := fun t=>Fin.addCases (motive:=fun _=>Fin (n+7)→R)
    (fun k=>orthogonalResidual (fun j=>W' t ((pp k).p j)) ((pp k).hp t)
      (coordinates (fun j=>Z' t (A' k j)) (α t k))) (fun j=>Z' t (F' j))
  have rel' := prepared_block_family_relative_scores ar W' Z' o good s' K S (fun t=>sp (τ t))
    A' allg sep α allp allm pp F' mem fsep caps
  have same : 3+f=2+(1+f) := by omega
  have es (Fn : Fin 2→Fin (n+7)→R) (D₀ : Fin (n+7)→R) (G : Fin f→Fin (n+7)→R)
      (i : Fin (3+f)) :
      Fin.addCases (motive:=fun _=>Fin (n+7)→R) (Fin.cases (Fn 0) (Fin.cases (Fn 1) (fun _ : Fin 1=>D₀))) G i =
      Fin.addCases (motive:=fun _=>Fin (n+7)→R) Fn
        (Fin.addCases (motive:=fun _=>Fin (n+7)→R) (fun _ : Fin 1=>D₀) G) (Fin.cast same i) := by
    have Cx : (Fin.cases (motive:=fun _=>Fin (n+7)→R) (Fn 0)
          (Fin.cases (Fn 1) (fun _ : Fin 1=>D₀))) =
        Fin.addCases (motive:=fun _=>Fin (n+7)→R) Fn (fun _ : Fin 1=>D₀) := by
      funext j
      refine Fin.addCases (m:=2) (n:=1) (motive:=fun j=>
        Fin.cases (motive:=fun _=>Fin (n+7)→R) (Fn 0) (Fin.cases (Fn 1) (fun _ : Fin 1=>D₀)) j =
          Fin.addCases (motive:=fun _=>Fin (n+7)→R) Fn (fun _ : Fin 1=>D₀) j) ?_ ?_ j
      · intro j
        have e : j=0 ∨ j=1 := (by decide : ∀ u : Fin 2,u=0 ∨ u=1) j
        rcases e with rfl|rfl <;> simp only [Fin.addCases_left] <;> rfl
      · intro j
        have e : j=0 := Fin.ext (by have q:=j.isLt;omega)
        subst j
        rw [Fin.addCases_right]
        rfl
    rw [Cx]
    exact (nested_guard_roles_reindex Fn (fun _ : Fin 1=>D₀) G same i).symm
  have Eraw t i : raw t i=raw' t (Fin.cast same i) := by
    let fn k := coordinates (fun j=>Z' t (A' k j)) (α t k)
    have eq : (fun k=>Z' t (F' k))=Fin.addCases (motive:=fun _=>Fin (n+7)→R) (fun _ : Fin 1=>ZD t) (fun j=>Z' t (F j)) := by
      funext k
      refine Fin.addCases (motive:=fun k=>Z' t (F' k)=Fin.addCases (motive:=fun _=>Fin (n+7)→R)
        (fun _ : Fin 1=>ZD t) (fun j=>Z' t (F j)) k) ?_ ?_ k
      · intro u
        simp only [F',Fin.addCases_left,ZD]
      · intro u
        simp only [F',Fin.addCases_right]
    change raw t i=Fin.addCases (motive:=fun _=>Fin (n+7)→R) fn (fun k=>Z' t (F' k)) (Fin.cast same i)
    rw [eq]
    exact es fn (ZD t) (fun j=>Z' t (F j)) i
  have Eproj t i : Proj t i=proj' t (Fin.cast same i) := by
    let fn k := orthogonalResidual (fun j=>W' t ((pp k).p j)) ((pp k).hp t)
      (coordinates (fun j=>Z' t (A' k j)) (α t k))
    have eq : (fun k=>Z' t (F' k))=Fin.addCases (motive:=fun _=>Fin (n+7)→R) (fun _ : Fin 1=>ZD t) (fun j=>Z' t (F j)) := by
      funext k
      refine Fin.addCases (motive:=fun k=>Z' t (F' k)=Fin.addCases (motive:=fun _=>Fin (n+7)→R)
        (fun _ : Fin 1=>ZD t) (fun j=>Z' t (F j)) k) ?_ ?_ k
      · intro u
        simp only [F',Fin.addCases_left,ZD]
      · intro u
        simp only [F',Fin.addCases_right]
    change Proj t i=Fin.addCases (motive:=fun _=>Fin (n+7)→R) fn (fun k=>Z' t (F' k)) (Fin.cast same i)
    rw [eq]
    exact es fn (ZD t) (fun j=>Z' t (F j)) i
  have rel i j (ne : i≠j) : RelativeScoreTail (fun t=>dot (raw t i) (raw t j)) (fun t=>dot (Proj t i) (Proj t j)) K := by
    simp only [Eraw,Eproj]
    exact rel' _ _ (fun h=>ne (Fin.ext (congrArg (fun u : Fin (2+(1+f))=>u.val) h)))
  have out := three_prepared_compact_plane_with_guard N Ni raw Proj K w g V oV wp nz wl vl rel
    (fun j=>by simp only [g,Fin.addCases_right])
  simpa only [ThreeGuardPlaneCircuit,V,g,Fin.addCases_left,Fin.addCases_right] using out

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
