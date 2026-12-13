import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- A library module (no `main`): top-level `normalize` and `det` collide with Mathlib at `_root_`.
-- Wrapping every module — including ones without `main` — in `namespace PastaLean.User.Root` keeps
-- the defs as `PastaLean.User.Root.normalize`. A cross-file importer enters the same namespace, so
-- `from this import normalize` stays unqualified after `import`.
def normalize := fun (xs : List Int) ↦ PastaLean.pySum xs

attribute [simp, taste_ingr] normalize

def normalize'rn := fun (xs : List Int) ↦ PastaLean.pySum xs

def det := fun (n : Int) ↦ n *ₚ n

attribute [simp, taste_ingr] det

def det'rn := fun (n : Int) ↦ n *ₚ n

end PastaLean.User.Root
