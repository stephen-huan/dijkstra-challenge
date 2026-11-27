{ lib
, stdenvNoCC
, python3
}:

stdenvNoCC.mkDerivation {
  name = "bubblewrap";
  src = ./.;

  strictDeps = true;
  __structuredAttrs = true;
  preferLocalBuild = true;

  buildInputs = [ python3 ];

  installPhase = ''
    runHook preInstall

    install -Dm755 bwrap.py -T $out/bin/bwrap

    runHook postInstall
  '';

  meta = {
    description = "Spoof bubblewrap";
    mainProgram = "bwrap";
    maintainers = with lib.maintainers; [ stephen-huan ];
  };
}
