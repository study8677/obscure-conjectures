import AWGNTwelfthTwoMacrosTwoGuardsFullTetrad
import AWGNTwelfthThreeTailGuardCompact
import AWGNFinitePositiveCircuitReindex
import AWGNTwelfthLoneGuardFourCircuitDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

theorem nested_guard_roles_reindex {A : Type} {q b f : Nat} (X : Fin q→A) (Y : Fin b→A) (F : Fin f→A)
    (sz : (q+b)+f=q+(b+f)) (a : Fin ((q+b)+f)) :
    Fin.addCases (motive:=fun _=>A) X (Fin.addCases (motive:=fun _=>A) Y F) (Fin.cast sz a)=
      Fin.addCases (motive:=fun _=>A) (Fin.addCases (motive:=fun _=>A) X Y) F a := by
  refine Fin.addCases (motive:=fun a=>Fin.addCases (motive:=fun _=>A) X
    (Fin.addCases (motive:=fun _=>A) Y F) (Fin.cast sz a)=
    Fin.addCases (motive:=fun _=>A) (Fin.addCases (motive:=fun _=>A) X Y) F a) ?_ ?_ a
  · intro a
    refine Fin.addCases (motive:=fun a=>Fin.addCases (motive:=fun _=>A) X
      (Fin.addCases (motive:=fun _=>A) Y F) (Fin.cast sz (Fin.castAdd f a))=
      Fin.addCases (motive:=fun _=>A) (Fin.addCases (motive:=fun _=>A) X Y) F (Fin.castAdd f a)) ?_ ?_ a
    · intro j
      have eq : Fin.cast sz (Fin.castAdd f (Fin.castAdd b j))=Fin.castAdd (b+f) j := Fin.ext rfl
      rw [eq,Fin.addCases_left,Fin.addCases_left,Fin.addCases_left]
    · intro j
      have eq : Fin.cast sz (Fin.castAdd f (Fin.natAdd q j))=Fin.natAdd q (Fin.castAdd f j) := Fin.ext rfl
      rw [eq,Fin.addCases_right,Fin.addCases_left,Fin.addCases_left,Fin.addCases_right]
  · intro j
    have eq : Fin.cast sz (Fin.natAdd (q+b) j)=Fin.natAdd q (Fin.natAdd b j) := Fin.ext (by simp;omega)
    rw [eq,Fin.addCases_right,Fin.addCases_right,Fin.addCases_right]

set_option maxHeartbeats 18000000 in
theorem TenthLowFamilyLabelsSixResidual.three_tail_two_macro_full_tetrad_dispatch {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (ha : B.a=3) (hq : B.q=2) (hb : B.b=2)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let F := Fin.addCases (motive:=fun _=>CentroidBlock m) B.D B.F
    let V : Fin (B.q+(B.b+f))→Fin (n+6)→R :=
      Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
    let g : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    OneMacroTerminalSixResidual base Z B.F (f+1) ∨
    HasTargetDotEdges (f+1) (fun t=>Fin.addCases
      (fun i=>coordinates (fun a=>Z t (B.A i a)) ((P.cov i).pk.α t)) (fun a=>Z t (F a))) ∨
      ∃ (a : Nat) (I : Fin (a+1)→Fin (B.q+(B.b+f))) (c : Fin (a+1)→R),
        1≤a ∧ a≤2 ∧ Function.Injective I ∧ (∀ i,g (I i)=0) ∧
        (∀ i,0<c i) ∧ coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
        (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
        (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) := by
  intro F V g
  classical
  rcases B.three_tail_guard_initial_compact ha P sp y yl with direct|⟨a,I,c,lo,hi,Ii,iz,cp,cz,basis,ort,full⟩
  · exact Or.inr (Or.inl (by simpa only [show B.q+(B.b+f)-3=f+1 by omega] using direct))
  by_cases small : a≤2
  · exact Or.inr (Or.inr ⟨a,I,c,lo,small,Ii,iz,cp,cz,basis,ort⟩)
  have ae : a=3 := by omega
  subst a
  let u : Fin 2→Fin B.q := Fin.cast hq.symm
  let d : Fin 2→Fin B.b := Fin.cast hb.symm
  have ui : Function.Injective u := fun a b e=>Fin.ext (congrArg (fun z : Fin B.q=>z.val) e)
  have di : Function.Injective d := fun a b e=>Fin.ext (congrArg (fun z : Fin B.b=>z.val) e)
  have un : u 0≠u 1 := fun e=>(by decide : (0:Fin 2)≠1) (ui e)
  have dn : d 0≠d 1 := fun e=>(by decide : (0:Fin 2)≠1) (di e)
  let C := Fin.addCases (motive:=fun _=>Fin (n+6)→R) (fun i=>(P.cov (u i)).pk.val) (fun l=>v (B.D (d l)))
  let w := Fin.addCases (motive:=fun _=>R) (fun i=>(P.cov (u i)).pk.weight) (fun _ : Fin 2=>0)
  let eq : 4+f=B.q+(B.b+f) := by omega
  let site : Fin 4→Fin (B.q+(B.b+f)) := fun j=>Fin.cast eq (Fin.castAdd f j)
  have macroIndex j : site (Fin.castAdd 2 j)=Fin.castAdd (B.b+f) (u j) := Fin.ext rfl
  have guard j : site (Fin.natAdd 2 j)=Fin.natAdd B.q (Fin.castAdd f (d j)) := Fin.ext (by simp only [site,Fin.val_cast,Fin.val_castAdd,Fin.val_natAdd,d];omega)
  have vre j : V (site j)=C j := Fin.addCases (motive:=fun j=>V (site j)=C j)
    (fun j=>by simp only [macroIndex,V,C,Fin.addCases_left])
    (fun j=>by simp only [guard,V,C,Fin.addCases_right,Fin.addCases_left]) j
  have gre j : g (site j)=w j := Fin.addCases (motive:=fun j=>g (site j)=w j)
    (fun j=>by simp only [macroIndex,g,w,Fin.addCases_left])
    (fun j=>by simp only [guard,g,w,Fin.addCases_right,Fin.addCases_left]) j
  have inside j (z : g j=0) : ∃ k,site k=j := by
    revert z
    refine Fin.addCases (motive:=fun j=>g j=0→∃ k,site k=j) ?_ ?_ j
    · intro j _
      exact ⟨Fin.castAdd 2 (Fin.cast hq j), (macroIndex _).trans (Fin.ext rfl)⟩
    · intro j
      refine Fin.addCases (motive:=fun j=>g (Fin.natAdd B.q j)=0→∃ k,site k=Fin.natAdd B.q j) ?_ ?_ j
      · intro j _
        exact ⟨Fin.natAdd 2 (Fin.cast hb j),(guard _).trans (Fin.ext rfl)⟩
      · intro j z
        have e : (1:R)=0 := by simpa only [g,Fin.addCases_right] using z
        grind only
  let re := fun j=>Classical.choose (inside (I j) (iz j))
  have reI j : site (re j)=I j := Classical.choose_spec (inside (I j) (iz j))
  have ri : Function.Injective re := fun a b e=>Ii ((reI a).symm.trans ((congrArg site e).trans (reI b)))
  let surj := fin_self_injection_surjective re ri
  let perm := fun j=>Classical.choose (surj j)
  have pm j : re (perm j)=j := Classical.choose_spec (surj j)
  have pi : Function.Injective perm := fun a b e=>(pm a).symm.trans ((congrArg re e).trans (pm b))
  have rwI j : I (perm j)=site j := (reI (perm j)).symm.trans (congrArg site (pm j))
  have ww j : w j=0 := (gre j).symm.trans ((congrArg g (rwI j)).symm.trans (iz (perm j)))
  have finite j : y j=(fun _=>0) := by
    let target := Fin.natAdd B.q (Fin.natAdd B.b j)
    have out k : I k≠target := by
      intro e
      have v := congrArg (fun j : Fin (B.q+(B.b+f))=>j.val) ((reI k).trans e)
      change (re k).val=B.q+(B.b+j.val) at v
      have h := (re k).isLt
      omega
    have Z := (full rfl target out).2.1
    simpa only [target,V,Fin.addCases_right] using Z
  obtain ⟨c',cp',cz',base'⟩ := positive_circuit_reindex (fun i=>V (I i)) c cp cz basis perm pi
  have row j : V (I (perm j))=C j := (congrArg V (rwI j)).trans (vre j)
  have CE : coordinates C c'=(fun _=>0) := (funext row) ▸ cz'
  have C0 : C 0=(P.cov (u 0)).pk.val := rfl
  have C1 : C 1=(P.cov (u 1)).pk.val := rfl
  have C2 : C 2=v (B.D (d 0)) := rfl
  have C3 : C 3=v (B.D (d 1)) := rfl
  have ci : CoordinateIndependent (Fin.cases (motive:=fun _=>Fin (n+6)→R) (P.cov (u 1)).pk.val
      (Fin.cases (motive:=fun _=>Fin (n+6)→R) (v (B.D (d 0))) (fun _ : Fin 1=>v (B.D (d 1))))) := by
    have e : (fun j : Fin 3=>V (I (perm j.succ)))=
        Fin.cases (motive:=fun _=>Fin (n+6)→R) (P.cov (u 1)).pk.val
          (Fin.cases (motive:=fun _=>Fin (n+6)→R) (v (B.D (d 0))) (fun _ : Fin 1=>v (B.D (d 1)))) := by
      funext j
      rw [row]
      have all : ∀ j : Fin 3,j=0 ∨ j=1 ∨ j=2 := by decide
      rcases all j with rfl|rfl|rfl <;> rfl
    exact e ▸ base'
  have sz : B.k (u 0)+B.k (u 1)=3 := (B.two_tail_count hq _ _ un).trans ha
  have nz u : 0<c' u/c' 0 := (dual_positive_quantities_nonzero _ _ (cp' u) (cp' 0)).2.2.2
  have balance a : (P.cov (u 0)).pk.val a+(c' 1/c' 0)*(P.cov (u 1)).pk.val a+
      (c' 2/c' 0)*v (B.D (d 0)) a+(c' 3/c' 0)*v (B.D (d 1)) a=0 := by
    have z := congrFun CE a
    rw [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at z
    change c' 0*C 0 a+(c' 1*C 1 a+(c' 2*C 2 a+c' 3*C 3 a))=0 at z
    rw [C0,C1,C2,C3] at z
    exact awgn_normalize_quad (c' 0) (c' 1) (c' 2) (c' 3) _ _ _ _ (cp' 0) (by grind only)
  exact Or.inl (B.rank_three_two_macros_two_guards_full_tetrad_terminal P (u 0) (u 1) un sz (d 0) (d 1) dn
    (ww 0) (ww 1) _ _ _ (nz 1) (nz 2) (nz 3) balance ci K0 sp y yl finite)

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
