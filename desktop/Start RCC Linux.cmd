@echo off
wsl.exe -e sh -c "exec ~/work/rcc-headed/desktop/run"
if errorlevel 1 pause
