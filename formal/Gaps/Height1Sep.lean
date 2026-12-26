import Gaps.Height1Data

/-!
# The separation at height one

The computation is divided into parts; each theorem uses some of the earlier ones.
-/

set_option Elab.async false

namespace Pronic.Gaps.Height1

theorem sep_1 : Num.SepOk num par 1 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0] :=
  Num.sepOk_of_sepT (exc := []) (f := 5)
    (by decide +kernel) (by simp)

theorem sep_2 : Num.SepOk num par 1 [0, 0, 0, 0, 0, 0, 0, 1] :=
  Num.sepOk_of_sepT (exc := [[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0]]) (f := 15)
    (by decide +kernel) (List.forall_mem_cons.2 ⟨sep_1, List.forall_mem_nil _⟩)

theorem sep_3 : Num.SepOk num par 1 [0, 0, 0, 0, 0, 0, 1] :=
  Num.sepOk_of_sepT (exc := []) (f := 8)
    (by decide +kernel) (by simp)

theorem sep_4 : Num.SepOk num par 1 [0, 0, 0, 0, 1, 0, 0, 1] :=
  Num.sepOk_of_sepT (exc := []) (f := 10)
    (by decide +kernel) (by simp)

theorem sep_5 : Num.SepOk num par 1 [0, 0, 0, 0, 0] :=
  Num.sepOk_of_sepT (exc := [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1]]) (f := 11)
    (by decide +kernel) (List.forall_mem_cons.2 ⟨sep_2, List.forall_mem_cons.2 ⟨sep_3, List.forall_mem_nil _⟩⟩)

theorem sep_6 : Num.SepOk num par 1 [0, 0, 0, 0] :=
  Num.sepOk_of_sepT (exc := [[0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1]]) (f := 15)
    (by decide +kernel) (List.forall_mem_cons.2 ⟨sep_5, List.forall_mem_cons.2 ⟨sep_4, List.forall_mem_nil _⟩⟩)

theorem sep_ok : Num.SepPats num par pats :=
  ⟨by decide +kernel, List.forall_mem_cons.2 ⟨⟨1, _, rfl, sep_6⟩, List.forall_mem_nil _⟩⟩

end Pronic.Gaps.Height1
