import AWGNOneReservedRegularOwner
import AWGNThreeGuardOneFreeRay
import AWGNThreeGuardComplementRay

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum dot)

def twoGuardFace (a b : Fin 3) : Fin 2→Fin 3 := Fin.cases a (fun _=>b)

theorem two_guard_face_injective {a b : Fin 3} (ab : a≠b) :
    Function.Injective (twoGuardFace a b) := by
  intro i j h
  refine Fin.cases (motive:=fun i=>twoGuardFace a b i=twoGuardFace a b j→i=j) ?_ ?_ i h
  · exact Fin.cases (motive:=fun j=>twoGuardFace a b 0=twoGuardFace a b j→0=j)
      (fun _=>rfl) (fun j h=>(ab h).elim) j
  · intro i
    exact Fin.cases (motive:=fun j=>twoGuardFace a b i.succ=twoGuardFace a b j→i.succ=j)
      (fun h=>(ab h.symm).elim) (fun j _=>congrArg Fin.succ (Subsingleton.elim i j)) j

theorem two_guard_face_covers {a b e : Fin 3} (ab : a≠b) (ae : a≠e) (be : b≠e) :
    ∀ j,j=e∨∃ i,twoGuardFace a b i=j := by
  intro j
  rcases three_distinct_guards_cover_indices a b e ab ae be j with x|x|x
  · exact Or.inr ⟨0,x.symm⟩
  · exact Or.inr ⟨1,x.symm⟩
  · exact Or.inl x

theorem two_guard_face_coordinates {d : Nat} (G : Fin 3→Fin d→R) (c : Fin 3→R)
    {a b e : Fin 3} (ab : a≠b) (ae : a≠e) (be : b≠e) (ze : c e=0) :
    coordinates G c=coordinates (fun i=>G (twoGuardFace a b i)) (fun i=>c (twoGuardFace a b i)) := by
  classical
  funext j
  change finSum (fun i=>c i*G i j)=finSum (fun i=>c (twoGuardFace a b i)*G (twoGuardFace a b i) j)
  have eq : (fun i=>c i*G i j)=(fun i=>if i=a then c a*G a j else if i=b then c b*G b j else 0) := by
    funext i
    rcases three_distinct_guards_cover_indices a b e ab ae be i with h|h|h
    · subst i;rw [ite_eq_left rfl]
    · subst i;rw [ite_eq_right (Ne.symm ab),ite_eq_left rfl]
    · subst i;rw [ite_eq_right (Ne.symm ae),ite_eq_right (Ne.symm be),ze,AwgnFieldToolkit.zero_mul]
  have eq' : (fun i : Fin 3=>if i=a then c a*G a j else if i=b then c b*G b j else 0)=
      (fun i=> (if i=a then c a*G a j else 0)+(if i=b then c b*G b j else 0)) := by
    funext u
    by_cases ua : u=a
    · subst u;simp only [ite_true,ab,ite_false,AwgnFieldToolkit.add_zero]
    · simp only [ua,ite_false,AwgnFieldToolkit.zero_add]
  rw [eq,eq',AwgnFieldProjection.finSum_add,AwgnFieldProjection.finSum_single,AwgnFieldProjection.finSum_single]
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
    AwgnFieldToolkit.add_zero]
  rfl

theorem two_guard_face_positive {c : Fin 3→R} {a b : Fin 3} (ap : 0<c a) (bp : 0<c b) :
    ∀ i,0<c (twoGuardFace a b i) := fun i=>
  Fin.cases (motive:=fun i=>0<c (twoGuardFace a b i)) ap (fun _=>bp) i


theorem append_reserved_guard_face_flat {m a : Nat}
    (A : Fin a→CentroidBlock m) (D : Fin 3→CentroidBlock m) (u v e : Fin 3) :
    appendReservedOwner (Fin.addCases A (fun j=>D (twoGuardFace u v j))) (D e)=
      Fin.addCases (m:=a) (n:=3) A (fun j=>D (Fin.addCases (twoGuardFace u v) (fun _ : Fin 1=>e) j)) := by
  funext x
  refine Fin.addCases (m:=a) (n:=3) (motive:=fun x=>appendReservedOwner (Fin.addCases A (fun j=>D (twoGuardFace u v j))) (D e) x=
    Fin.addCases (m:=a) (n:=3) A (fun j=>D (Fin.addCases (twoGuardFace u v) (fun _ : Fin 1=>e) j)) x) ?_ ?_ x
  · intro i
    have eq : Fin.castAdd 3 i=Fin.castAdd 1 (Fin.castAdd 2 i) := Fin.ext rfl
    rw [Fin.addCases_left,eq,append_reserved_owner_left,Fin.addCases_left]
  · intro i
    rw [Fin.addCases_right]
    refine Fin.addCases (motive:=fun i=>appendReservedOwner (Fin.addCases A (fun j=>D (twoGuardFace u v j))) (D e)
      (Fin.natAdd a i)=D (Fin.addCases (twoGuardFace u v) (fun _ : Fin 1=>e) i)) ?_ ?_ i
    · intro j
      have eq : Fin.natAdd a (Fin.castAdd 1 j)=Fin.castAdd 1 (Fin.natAdd a j) := Fin.ext rfl
      rw [eq,append_reserved_owner_left,Fin.addCases_right,Fin.addCases_left]
    · intro j
      have eq : Fin.natAdd a (Fin.natAdd 2 j)=Fin.natAdd (a+2) j := Fin.ext (by change a+(2+j.val)=a+2+j.val;omega)
      rw [eq,append_reserved_owner_right,Fin.addCases_right]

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
