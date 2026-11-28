"""Update xrchz/isabelle-opentheory's opentheory.ML (Isabelle2019) for Isabelle2025/2026."""

import sys
from pathlib import Path


def patch(src: Path, dst: Path) -> None:
    text = src.read_text()

    text = text.replace(
        "val read_article : string -> Position.T -> (string * string) list -> theory -> theory",
        "val read_article : Input.source -> (string * string) list -> theory -> theory",
    )
    text = text.replace("Thm.instantiate (", "inst_thm (")
    text = text.replace(
        'fun internal_err msg = raise ERR ("Internal error: " ^ msg)',
        'fun internal_err msg = raise ERR ("Internal error: " ^ msg)\n'
        "fun inst_thm (ts, xs) = Thm.instantiate (TVars.make ts, Vars.make xs)",
    )
    text = text.replace(
        'val def = Thm.no_attributes (Binding.suffix_name "_def" bind, eqn)\n'
        "    val (def_thm, thy) = yield_singleton (Global_Theory.add_defs false) def thy",
        'val (def_thm, thy) = Global_Theory.add_def (Binding.suffix_name "_def" bind, eqn) thy',
    )
    text = text.replace("resolve_tac x [CollectI]", "resolve_tac x [@{thm CollectI}]")
    text = text.replace(
        "Thm.generalize (tfrees, []) idx th",
        "Thm.generalize (Names.make_set tfrees, Names.empty) idx th",
    )
    text = text.replace(
        "Thm.generalize ([], [x]) idx th'",
        "Thm.generalize (Names.empty, Names.make_set [x]) idx th'",
    )
    text = text.replace(
        "Drule.instantiate_normalize ([], [(((x, idx), ty), ct)]) th''",
        "Drule.instantiate_normalize (TVars.empty, Vars.make [(((x, idx), ty), ct)]) th''",
    )
    text = text.replace(
        "    File.fold_lines\n"
        "      (fn line => fn (i, x) =>\n"
        "        let\n"
        "          val x' = (step (parse line) x handle ERR s => handler i s)\n"
        "        in\n"
        "          (i+1, x')\n"
        "        end\n"
        "      )\n"
        "      path\n"
        "      (1, {stack = [], dict = Inttab.empty, thy =  thy0, version = 5})",
        "    fold\n"
        "      (fn line => fn (i, x) =>\n"
        "        let\n"
        "          val x' = (step (parse line) x handle ERR s => handler i s)\n"
        "        in\n"
        "          (i+1, x')\n"
        "        end\n"
        "      )\n"
        "      (File.read_lines path)\n"
        "      (1, {stack = [], dict = Inttab.empty, thy =  thy0, version = 5})",
    )
    text = text.replace(
        "fun read_article name pos renamings thy =\n"
        "  let\n"
        "    val full_path = Resources.check_file (Proof_Context.init_global thy) NONE (name, pos)\n"
        "  in raw_read_article full_path renamings thy end\n\n"
        "fun read_article_command name pos renamings = Toplevel.generic_theory (fn gthy =>\n"
        "  let\n"
        "    val read = read_article name pos renamings\n"
        "  in Context.mapping read (Local_Theory.background_theory read) gthy\n"
        "  end);\n\n"
        "val _ =\n"
        '  Outer_Syntax.command \\<^command_keyword>\\<open>art_file\\<close> "read opentheory article file"\n'
        "    (Parse.position Parse.path -- Scan.repeat (Parse.string --| \\<^keyword>\\<open>\\<rightharpoonup>\\<close> -- Parse.string)  >>\n"
        "      (fn ((name, pos), renamings) => read_article_command name pos renamings));",
        "fun read_article src renamings thy =\n"
        "  let\n"
        "    val full_path = Resources.check_file (Proof_Context.init_global thy) NONE src\n"
        "  in raw_read_article full_path renamings thy end\n\n"
        "fun read_article_command src renamings = Toplevel.generic_theory (fn gthy =>\n"
        "  let\n"
        "    val read = read_article src renamings\n"
        "  in Context.mapping read (Local_Theory.background_theory read) gthy\n"
        "  end);\n\n"
        "val _ =\n"
        '  Outer_Syntax.command \\<^command_keyword>\\<open>art_file\\<close> "read opentheory article file"\n'
        "    (Parse.path_input -- Scan.repeat (Parse.string --| \\<^keyword>\\<open>\\<rightharpoonup>\\<close> -- Parse.string)  >>\n"
        "      (fn (src, renamings) => read_article_command src renamings));",
    )

    dst.write_text(text)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit(f"usage: {sys.argv[0]} <src/opentheory.ML> <dst/opentheory.ML>")
    patch(Path(sys.argv[1]), Path(sys.argv[2]))
