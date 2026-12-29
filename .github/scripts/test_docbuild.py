"""Check the declaration anchors produced for structure parents by doc-gen4."""

import unittest

from docs.docbuild.build import ModulePage


class ModulePageTests(unittest.TestCase):
    def test_parent_projections(self):
        page = ModulePage()
        page.feed("""
<div id="Child" class="decl">
  <div class="decl_header">
    <span id="parameter" class="decl_args">V</span>
    <span class="decl_extends">extends</span>
    <span id="Child.toLeft"><span class="fn">Left V</span></span>,
    <span id="Child.toRight">Right</span>
    <span class="decl_args"> :</span><span id="result">Type</span>
  </div>
  <span id="other">Other text</span>
</div>""")
        page.close()
        self.assertEqual(page.declarations, {"Child", "Child.toLeft", "Child.toRight"})

    def test_missing_projection(self):
        page = ModulePage()
        page.feed("""
<div class="decl_header">
  <span class="decl_extends">extends</span>
  <span><a href="Left.html#Child.toLeft">Left</a></span>
</div>
<span id="Child.toLeft">Mentioned in documentation</span>""")
        page.close()
        self.assertNotIn("Child.toLeft", page.declarations)
