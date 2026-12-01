#!/usr/bin/env python3
"""Re-assemble lean/AutoconvolutionUpper.lean from lean_parts/ and the generated certificate fragment.
usage: python3 assemble.py <cert6.frag> <out.lean>      (run from anywhere; the file header is taken from the committed
lean/AutoconvolutionUpper.lean, so the output reproduces it byte-for-byte when the fragment is the committed certificate)"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", ".."))
parts = os.path.join(here, "lean_parts")
frag_path, out_path = sys.argv[1], sys.argv[2]
hdr = open(os.path.join(root, "lean", "AutoconvolutionUpper.lean")).read()
hdr = hdr[:hdr.index("namespace Erdos840AC")] + "namespace Erdos840AC\n"
tail = '''
#print axioms Erdos840AC.pairs_le
#print axioms Erdos840AC.quasiSidon_le_of_cert
#print axioms Erdos840AC.chk_sound
#print axioms Erdos840AC.cert_of_forest
#print axioms Erdos840AC.cert6
#print axioms Erdos840AC.quasiSidon_le_sqrt_100_29
#print axioms Erdos840AC.quasiSidon_le_pikhurko
'''
rm = lambda s: s.replace("\nend Erdos840AC\n", "\n")
rd = lambda n: open(os.path.join(parts, n)).read()
c = rd("Count.lean"); c = rm(c[c.index("/-- number of elements"):])
body = c + rd("Reduction.part") + rm(rd("Asym.part")) + rd("Check.part") + rm(rd("Sound.part"))
open(out_path, "w").write(hdr + "\n" + body + "\n" + open(frag_path).read() + rd("final.part") + "\nend Erdos840AC\n" + tail)
