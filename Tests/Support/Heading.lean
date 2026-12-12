module

public import Theory.Core.Heading

/-!
Hidden heading metadata for ordinary-import clients.
Execution must use raw syntax rather than unfold this
wrapper around a checked expression's stored heading.
-/

namespace Tests

variable {α ι : Type} [Attributes α] [Sorts ι]

/-- Hide computational metadata behind a module boundary. -/
public def hiddenHeading (H : Heading α ι) : Heading α ι := H

/-- The hidden metadata preserves the heading exactly. -/
public theorem hiddenHeading_eq (H : Heading α ι) :
    hiddenHeading H = H := by
  rfl

end Tests
