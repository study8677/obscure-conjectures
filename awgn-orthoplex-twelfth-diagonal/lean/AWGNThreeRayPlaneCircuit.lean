import AWGNTwelfthLoneGuardHistoricalTripleCanonical
import AWGNFinitePositiveCircuitReindex
import AWGNAppendGuardSizedWitness
import AWGNCompactNormalPlaneNoGuards

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 12000000 in
theorem three_ray_plane_circuit {d f a : Nat}
    (Ω : Fin 2→R) (X : Fin 2→Fin d→R) (D : Fin d→R) (y : Fin f→Fin d→R)
    (Pr : Nat→Fin (2+(f+1))→Fin d→R)
    (J : Fin (a+1)→Fin (2+(f+1))) (c : Fin (a+1)→R) (lo : 1≤a) (hi : a≤2)
    (Ji : Function.Injective J) (cp : ∀ i,0<c i)
    (Jz : ∀ i,Fin.addCases (motive:=fun _=>R) Ω (Fin.cases (motive:=fun _=>R) 0 (fun _ : Fin f=>(1:R))) (J i)=0)
    (cz : coordinates (fun i=>Fin.addCases (motive:=fun _=>Fin d→R) X (Fin.cases D y) (J i)) c=(fun _=>0))
    (bas : ∀ j,CoordinateIndependent (fun i=>Fin.addCases (motive:=fun _=>Fin d→R) X (Fin.cases D y) (J (omitFamilyIndex j i))))
    (others : ∀ j,(∀ i,J i≠j)→∀ i,dot (Fin.addCases (motive:=fun _=>Fin d→R) X (Fin.cases D y) (J i))
      (Fin.addCases (motive:=fun _=>Fin d→R) X (Fin.cases D y) j)=0)
    (full : a=2→∀ j,(∀ i,J i≠j)→
      0<Fin.addCases (motive:=fun _=>R) Ω (Fin.cases (motive:=fun _=>R) 0 (fun _ : Fin f=>(1:R))) j ∧
      Fin.addCases (motive:=fun _=>Fin d→R) X (Fin.cases D y) j=(fun _=>0) ∧ ∀ k,RealConverges (fun t=>Pr t j k) 0) :
    let z := Fin.lastCases (motive:=fun _=>Fin d→R) D X
    let g := Fin.lastCases (motive:=fun _=>R) 0 Ω
    (∃ b e : Fin 3, b≠e ∧ g b=0 ∧ g e=0 ∧ PositivePairCancellation (z b) (z e) ∧
      (∀ j,j≠b→j≠e→dot (z b) (z j)=0 ∧ dot (z e) (z j)=0) ∧
      (∀ j,dot (z b) (y j)=0 ∧ dot (z e) (y j)=0)) ∨
    ((∀ b,g b=0) ∧ (∀ j,y j=(fun _=>0) ∧
      ∀ k,RealConverges (fun t=>Pr t (Fin.natAdd 2 j.succ) k) 0) ∧
      PositiveTripleCancellation (z 0) (z 1) (z 2) ∧
      CoordinateIndependent (fun i : Fin 2=>z i.succ)) := by
  intro z g
  classical
  let V := Fin.addCases (motive:=fun _=>Fin d→R) X (Fin.cases D y)
  let w := Fin.addCases (motive:=fun _=>R) Ω (Fin.cases 0 (fun _ : Fin f=>(1:R)))
  let sz : 2+(f+1)=3+f := by omega
  let site : Fin 3→Fin (2+(f+1)) := fun j=>Fin.cast sz.symm (Fin.castAdd f j)
  have sc j : Fin.cast sz (site j)=Fin.castAdd f j := Fin.ext rfl
  have vs j : V (site j)=z j := by
    simpa only [V,z,sc,Fin.addCases_left] using append_guard_reindex X D y sz (site j)
  have ws j : w (site j)=g j := by
    simpa only [w,g,sc,Fin.addCases_left] using append_guard_reindex Ω 0 (fun _ : Fin f=>(1:R)) sz (site j)
  have si : Function.Injective site := fun a b e=>Fin.ext (congrArg (fun j : Fin (2+(f+1))=>j.val) e)
  have zn j l : site j≠Fin.natAdd 2 (Fin.succ l) := by
    intro e
    have q := congrArg (fun j : Fin (2+(f+1))=>j.val) e
    change j.val=2+(l.val+1) at q
    have lt := j.isLt
    omega
  have av i (iz : w i=0) : ∃ j,site j=i := by
    revert iz
    refine Fin.addCases (motive:=fun i=>w i=0→∃ j,site j=i) ?_ ?_ i
    · exact fun j _=>⟨j.castSucc,Fin.ext rfl⟩
    · intro j
      refine Fin.cases (motive:=fun j=>w (Fin.natAdd 2 j)=0→∃ b,site b=Fin.natAdd 2 j)
        (fun _=>⟨Fin.last 2,Fin.ext rfl⟩) ?_ j
      intro b eq
      have e : (1:R)=0 := by simpa only [w,Fin.addCases_right,Fin.cases_succ] using eq
      grind only
  let re := fun u=>Classical.choose (av (J u) (Jz u))
  have hh u : site (re u)=J u := Classical.choose_spec (av (J u) (Jz u))
  have ri : Function.Injective re := fun a b eq=>Ji ((hh a).symm.trans ((congrArg site eq).trans (hh b)))
  have wj u : g (re u)=0 := (ws _).symm.trans ((congrArg w (hh u)).trans (Jz u))
  have vj u : V (J u)=z (re u) := (congrArg V (hh u)).symm.trans (vs _)
  have ya (j : Fin f) : ∀ u,J u≠Fin.natAdd 2 j.succ := fun u e=>zn _ _ ((hh u).trans e)
  have fY (j : Fin f) : V (Fin.natAdd 2 j.succ)=y j := by simp only [V,Fin.addCases_right,Fin.cases_succ]
  have ca : a=1 ∨ a=2 := by omega
  rcases ca with rfl|rfl
  · left
    refine ⟨re 0,re 1,(fun e=>(by decide : (0:Fin 2)≠1) (ri e)),wj 0,wj 1,
      ⟨c 0,c 1,cp 0,cp 1,?_⟩,?_ ,?_⟩
    · intro k
      have e := congrFun cz k
      rw [awgn_coordinates_two] at e
      change c 0*V (J 0) k+c 1*V (J 1) k=0 at e
      simpa only [vj] using e
    · intro j jb je
      have out : ∀ u,J u≠site j := by
        have all : ∀ u : Fin 2,u=0 ∨ u=1 := by decide
        intro u e
        rcases all u with rfl|rfl
        · exact jb (si ((hh 0).trans e)).symm
        · exact je (si ((hh 1).trans e)).symm
      have both u : dot (z (re u)) (z j)=0 := by
        have e : dot (V (J u)) (V (site j))=0 := others _ out u
        simpa only [vj,vs] using e
      exact ⟨both 0,both 1⟩
    · intro j
      have both u : dot (z (re u)) (y j)=0 := by
        have e : dot (V (J u)) (V (Fin.natAdd 2 j.succ))=0 := others _ (ya j) u
        simpa only [vj,fY] using e
      exact ⟨both 0,both 1⟩
  · right
    have surj := fin_self_injection_surjective re ri
    let perm := fun u=>Classical.choose (surj u)
    have pm u : re (perm u)=u := Classical.choose_spec (surj u)
    have pi : Function.Injective perm := fun a b eq=>(pm a).symm.trans ((congrArg re eq).trans (pm b))
    have new u : V (J (perm u))=z u := (vj _).trans (congrArg z (pm u))
    obtain ⟨c',cp',cz',bas'⟩ := positive_circuit_reindex (fun i=>V (J i)) c cp cz bas perm pi
    refine ⟨fun u=>by simpa only [pm] using wj (perm u),?_ ,⟨c' 0,c' 1,c' 2,cp' 0,cp' 1,cp' 2,?_⟩,?_⟩
    · intro j
      have T := full rfl _ (ya j)
      exact ⟨(fY j).symm.trans T.2.1,T.2.2⟩
    · intro a
      have h := congrFun cz' a
      rw [awgn_coordinates_three] at h
      simpa only [new] using h
    · have eq : (fun i : Fin 2=>V (J (perm i.succ)))=(fun i : Fin 2=>z i.succ) := funext (fun i=>new _)
      exact eq ▸ bas'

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
